-- Prove2me | solution 1 for GlobalTheory.ArcLie.exists_exp_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:55:32.55591+00:00
-- url     : https://prove2.me/submissions/b7ab895c-7e6c-4b39-8b58-619775f49d3e

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_93.hex_60.Thm_GlobalTheory_ArcLie_isDerivAt0_lift
import Theorems.hex_7e.hex_69.Thm_GlobalTheory_ArcLie_ptF_snd
import Theorems.hex_13.hex_38.Thm_GlobalTheory_ArcLie_lf_fst
import Theorems.hex_55.hex_95.Thm_GlobalTheory_ArcLie_lf_snd
import Theorems.hex_d1.hex_a8.Thm_GlobalTheory_ArcLie_isHolTo_slice
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits NumberField Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod GlobalTheory.ArcQ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.ArcLie
theorem _root_.solution (Y : Model Xo c β) {σ : c.F →+* ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
    (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (i : Fin Fu.n)
    (P : (Fu.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (Fu.Di i) ty P) (y : FrPt Xo c (CAt σ))
    (z : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Fin g → ℂ)) (h : AnLie Fu i P y z) :
    ∃ xF : (Fin g → ℂ) → (Sp ℂ ⟶ Y.oF.t.G.left), (∀ w, xF w ≫ Y.m0.toSABMap.φ = (Fu.ex i P w).left ∧
      xF w ≫ Y.oF.t.G.hom ≫ pullback.snd _ _ = spMap σ) ∧
      ∀ τ k, IsDerivAt0 xF (z τ k) (lf (S := CAt σ) Y y _ (y.tan τ k)) := by
  let x' : Sp ℂ ⟶ Xo.XF c := ptF (S := CAt σ) y
  have hx : x' ≫ pullback.fst _ _ = Fu.u i P := (ptF_fst (S := CAt σ) y).trans h.1
  have hx2 : x' ≫ pullback.snd _ _ = spMap σ := ptF_snd (S := CAt σ) y
  let xF : (Fin g → ℂ) → (Sp ℂ ⟶ Y.oF.t.G.left) := fun w =>
    Y.m0.toSABMap.cart.1.lift (Fu.ex i P w).left x' ((Over.w (Fu.ex i P w)).trans hx.symm)
  have h1 : ∀ w, xF w ≫ Y.m0.toSABMap.φ = (Fu.ex i P w).left := fun w => IsPullback.lift_fst _ _ _ _
  have h2 : ∀ w, xF w ≫ Y.oF.t.G.hom = x' := fun w => IsPullback.lift_snd _ _ _ _
  have hol : IsHolTo Set.univ (fun w => (show Sp ℂ ⟶ _ from (Fu.ex i P w).left)) :=
    isHolTo_slice (fun w => (Fu.ex i P w).left) (Fu.hol i 0 Set.univ (fun _ => P) isOpen_univ
      ⟨fun _ _ => hP, fun _ => differentiableOn_const _⟩).2
  refine ⟨xF, fun w => ⟨h1 w, by rw [← Category.assoc, h2, hx2]⟩, fun τ k => ?_⟩
  have h4 : (fun w => xF w ≫ Y.m0.toSABMap.φ) = fun w => (show Sp ℂ ⟶ _ from (Fu.ex i P w).left) := funext h1
  refine isDerivAt0_lift (φ := Y.m0.toSABMap.φ) Y.m0.toSABMap.cart.1 x' xF h2 (h4 ▸ hol) _ (lf_snd (S := CAt σ) Y y _ _) ?_
  rw [h4]
  exact (lf_fst (S := CAt σ) Y y _ (y.tan τ k)).symm ▸ h.2 τ k
end GlobalTheory.ArcLie
