-- Prove2me | Theorems.hex_03.hex_c0.Thm_GlobalTheory_ChainDesc_SheafPsi_psi_res
-- name    : GlobalTheory.ChainDesc.SheafPsi.psi_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:31:07.039067+00:00
-- url     : https://prove2.me/theorems/03c026de-686a-5f5f-8b8d-5d94082e105b
-- title:
--   Sheaf Psi: psi res
-- statement:
--   The Sheaf Psi construction uses the psi res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPFibre.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalChainsGlueCharPFibre.lean#L65-L77

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveMapsGlueAffineCoverStatement
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_d9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibre
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.SheafPsi
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] {B : GlobalTheory.Vert.Model O}
  {Λ : Type} [CommRing Λ] {h o : ℕ} {Lie Om : AM B Λ} {π : Γ(B.X, ⊤)} {γ : ℕ → Γ(B.X, ⊤)}
  {M : Λ →+* Matrix (Fin h) (Fin h) ℤ} {E : ℕ → B.X.Modules} {ι : ∀ n, E n ⟶ freeModule B.X (Fin h)}
  {n : ℕ} {Q Q' : AM B Λ} {t : E n ⟶ Q.V} {t' : E (n + 1) ⟶ Q'.V}

theorem GlobalTheory.ChainDesc.SheafPsi.psi_res (hn : n < o) (k' : IsQuot M (ι (n + 1)) (baseOn h π) Q' t') {W W' : B.X.Opens} (hW : IsAffineOpen W)
    (hle : W' ≤ W) (D : ChainOn p h o Lie Om π γ W) (hD : Fits ι D) (D' : ChainOn p h o Lie Om π γ W')
    (hr : ResMap hle D D') (ψ : Γ(Q'.V, W) →+ Γ(Q.V, W)) (χ : Γ(Q'.V, W') →+ Γ(Q.V, W'))
    (hψ : ∀ (s' : Γ(E (n + 1), W)) (s : Γ(E n, W)) (x' : D.L (n + 1)) (x : D.L n), x'.1 = crd (ι (n + 1)) W s' →
      x.1 = crd (ι n) W s → D.ψ n (Submodule.Quotient.mk x') = Submodule.Quotient.mk x → ψ (t'.app W s') = t.app W s)
    (hχ : ∀ (s' : Γ(E (n + 1), W')) (s : Γ(E n, W')) (x' : D'.L (n + 1)) (x : D'.L n), x'.1 = crd (ι (n + 1)) W' s' →
      x.1 = crd (ι n) W' s → D'.ψ n (Submodule.Quotient.mk x') = Submodule.Quotient.mk x → χ (t'.app W' s') = t.app W' s)
    (u : Γ(Q'.V, W)) : χ (resM Q'.V hle u) = resM Q.V hle (ψ u) := by sorry
