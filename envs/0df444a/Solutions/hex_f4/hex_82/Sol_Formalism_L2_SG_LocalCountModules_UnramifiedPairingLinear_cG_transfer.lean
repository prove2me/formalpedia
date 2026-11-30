-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear.cG_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:26.112352+00:00
-- url     : https://prove2.me/submissions/a0a55e8f-2003-4c64-b81e-6ffba702b928

import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Definitions.hex_01.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_MulVecSingleApply
import Theorems.hex_db.hex_52.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_lam_cG
import Theorems.hex_7f.hex_44.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_lamS_cG
import Theorems.hex_ac.hex_6d.Thm_Formalism_L2_SG_LocalCountModules_UnramifiedPairingLinear_uniq_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
theorem _root_.solution (hcj : ∀ x, cj (cj x) = x) (Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) O)
    (hu₁ : IsUnit (Z₁.map O.subtype).det) (hu₂ : IsUnit (Z₂.map O.subtype).det) (T T' : E)
    (hG₁ : IsUnit (gramC cj (Z₁.map O.subtype) T T').det)
    (hG₂ : IsUnit (gramC cj (Z₂.map O.subtype) T T').det)
    (hκ : (Z₂.map O.subtype)⁻¹ (Fin.last r) (Fin.last r) = (Z₁.map O.subtype)⁻¹ (Fin.last r) (Fin.last r))
    (Y₁ Y₂ : Ix r → O)
    (hl : lamC (Z₂.map O.subtype) (fun j => (Y₂ (Sum.inl j) : E)) =
      lamC (Z₁.map O.subtype) (fun j => (Y₁ (Sum.inl j) : E)))
    (hl' : lamStarC cj (Z₂.map O.subtype) (fun j => (Y₂ (Sum.inr j) : E)) =
      lamStarC cj (Z₁.map O.subtype) (fun j => (Y₁ (Sum.inr j) : E))) :
    cG O cj Z₂ T T' Y₂ (Sum.inl (Fin.last r)) = cG O cj Z₁ T T' Y₁ (Sum.inl (Fin.last r)) ∧
      cG O cj Z₂ T T' Y₂ (Sum.inr (Fin.last r)) = cG O cj Z₁ T T' Y₁ (Sum.inr (Fin.last r)) := by
  rw [lam_cG O cj Z₂ hu₂ T T' hG₂, lam_cG O cj Z₁ hu₁ T T' hG₁, ← hκ] at hl
  rw [lamS_cG O cj Z₂ hu₂ T T' hG₂, lamS_cG O cj Z₁ hu₁ T T' hG₁, ← hκ] at hl'
  obtain ⟨h1, h2⟩ := uniq_core O cj hcj Z₂ hu₂ T T' hG₂
    (cG O cj Z₂ T T' Y₂ (Sum.inr (Fin.last r)) - cG O cj Z₁ T T' Y₁ (Sum.inr (Fin.last r)))
    (cG O cj Z₂ T T' Y₂ (Sum.inl (Fin.last r)) - cG O cj Z₁ T T' Y₁ (Sum.inl (Fin.last r)))
    (by linear_combination hl) (by linear_combination hl')
  exact ⟨sub_eq_zero.1 h2, sub_eq_zero.1 h1⟩
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
