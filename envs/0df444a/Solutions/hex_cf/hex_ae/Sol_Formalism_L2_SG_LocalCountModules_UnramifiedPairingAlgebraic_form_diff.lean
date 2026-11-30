-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic.form_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:26:09.90813+00:00
-- url     : https://prove2.me/submissions/e8a79dbf-3abf-40f2-a91a-34cc2f409676

import Definitions.hex_d2.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LiftRepMem
import Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Definitions.hex_bc.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BwdExists
import Theorems.hex_c1.hex_ca.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_lam_keep
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_cG_transfer
import Theorems.hex_64.hex_c4.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_formC_eqG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
variable (hcj : ∀ x, cj (cj x) = x) (hO : ∀ x ∈ O, cj x ∈ O) (t t' : O)
  (hcT : cj (t : E) = t) (hcT' : cj (t' : E) = t') {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O}
  (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det)
  (hκ : kap O Z₂ = kap O Z₁)
  (hG₁ : IsUnit (gramC cj (Z₁.map O.subtype) t t').det)
  (hG₂ : IsUnit (gramC cj (Z₂.map O.subtype) t t').det)
include hcj hu₁ hu₂ hκ hG₁ hG₂
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
theorem _root_.solution (p : PairSet O cj hO Z₁ Z₂) (Y Y₂ W W₂ : Ix r → O)
    (hy : p.1.1 (Submodule.Quotient.mk fun j => Y (Sum.inl j)) = Submodule.Quotient.mk fun j => Y₂ (Sum.inl j))
    (hy' : p.1.2 (Submodule.Quotient.mk fun j => Y (Sum.inr j)) = Submodule.Quotient.mk fun j => Y₂ (Sum.inr j))
    (hw : p.1.1 (Submodule.Quotient.mk fun j => W (Sum.inl j)) = Submodule.Quotient.mk fun j => W₂ (Sum.inl j))
    (hw' : p.1.2 (Submodule.Quotient.mk fun j => W (Sum.inr j)) = Submodule.Quotient.mk fun j => W₂ (Sum.inr j)) :
    formC O cj (Z₂.map O.subtype) t t' Y₂ W₂ - formC O cj (Z₁.map O.subtype) t t' Y W ∈ O := by
  have hl : lamC (Z₂.map O.subtype) (fun j => ((Y₂ (Sum.inl j) : O) : E)) =
      lamC (Z₁.map O.subtype) (fun j => ((Y (Sum.inl j) : O) : E)) :=
    lam_keep O hu₁ hu₂ p.1.1.toLinearMap p.2.1.1 _ _ hy
  have hs : lamStarC cj (Z₂.map O.subtype) (fun j => ((Y₂ (Sum.inr j) : O) : E)) =
      lamStarC cj (Z₁.map O.subtype) (fun j => ((Y (Sum.inr j) : O) : E)) :=
    p.2.2.1 _ _ hy'
  have hlw : lamC (Z₂.map O.subtype) (fun j => ((W₂ (Sum.inl j) : O) : E)) =
      lamC (Z₁.map O.subtype) (fun j => ((W (Sum.inl j) : O) : E)) :=
    lam_keep O hu₁ hu₂ p.1.1.toLinearMap p.2.1.1 _ _ hw
  have hsw : lamStarC cj (Z₂.map O.subtype) (fun j => ((W₂ (Sum.inr j) : O) : E)) =
      lamStarC cj (Z₁.map O.subtype) (fun j => ((W (Sum.inr j) : O) : E)) :=
    p.2.2.1 _ _ hw'
  obtain ⟨hc1, hc2⟩ := cG_transfer O cj hcj Z₁ Z₂ hu₁ hu₂ _ _ hG₁ hG₂ hκ Y Y₂ hl hs
  have hb1 := p.2.2.2 _ _ _ _ hy hw'
  have hb2 := p.2.2.2 _ _ _ _ hw hy'
  rw [formC_eqG O cj hcj Z₂ hu₂ _ _ hG₂, formC_eqG O cj hcj Z₁ hu₁ _ _ hG₁, hc1, hc2, hlw, hsw]
  have key : ∀ a b c d X X' : E,
      (a + cj b + X + X') - (c + cj d + X + X') = (a - c) + cj (b - d) := by
    intro a b c d X X'
    rw [map_sub]
    ring
  rw [key]
  exact add_mem hb1 (hO _ hb2)
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
