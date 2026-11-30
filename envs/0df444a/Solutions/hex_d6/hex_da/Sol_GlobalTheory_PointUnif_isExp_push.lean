-- Prove2me | solution 1 for GlobalTheory.PointUnif.isExp_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:45:29.375077+00:00
-- url     : https://prove2.me/submissions/bdff88fb-9722-43ca-8866-51444056d972

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_62.hex_ea.Thm_GlobalTheory_PointUnif_deriv_comp
import Theorems.hex_f7.hex_2c.Thm_GlobalTheory_PointUnif_deriv_unique
import Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PointUnif_isHolTo_comp
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_TangentOrigin_ex_zero_left
import Theorems.hex_2a.hex_2a.Thm_GlobalTheory_TangentOrigin_tangent_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointUnif
open GlobalTheory.TangentOrigin GlobalTheory.LieEtale GlobalTheory.EigenSplit
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp ℂ ⟶ S} {g g' : ℕ}
variable {e : (Fin g → ℂ) → (Over.mk y ⟶ G)}
variable {O : Type} [CommRing O] (act : OAct O G)
namespace GlobalTheory.PointUnif
theorem _root_.solution {G' : Over (Sp ℂ)} [GrpObj G'] {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G y φ)
    {L : LB G'.left} (u : HolUnif G' L g) (h1 : ∀ v, IsTangent v → ∃! w, u.IsDiff w v)
    (h2 : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) (Φ : (𝟙_ (Over (Sp ℂ)) ⟶ G') ≃* (Over.mk y ⟶ G))
    (hΦ : ∀ x, (Φ x).left = x.left ≫ φ) : IsExp fun z => Φ (u.ex z) := by
  have hd : ∀ w (v : epsR ℂ ⟶ G'), IsTangent v → u.IsDiff w v →
      IsDerivAt0 (fun z => (Φ (u.ex z)).left) w (v.left ≫ φ) := fun w v hv hw => by
    simp only [hΦ]
    exact deriv_comp (e := fun z => (u.ex z).left) ⟨tangent_comp hv, hw⟩ φ
  let Ψ : (epsR ℂ ⟶ G') ≃* (epsPt y ⟶ G) := ObjPull.pushEquiv hφ (epsR ℂ)
  refine ⟨fun z w => by simp only [u.ex_add, map_mul], Φ.surjective.comp u.ex_onto, ?_, fun w => ?_, fun v hv => ?_⟩
  · simp only [hΦ]
    refine isHolTo_comp (e := fun z => (u.ex z).left) (fun U f => ?_) φ
    simp only [Set.mem_univ, true_and]
    exact u.hol U f
  · obtain ⟨v, ⟨hv, hw⟩, -⟩ := h2 w
    exact ⟨Ψ v, hd w v hv hw, fun v' hv' => Over.OverMorphism.ext (deriv_unique hv' (hd w v hv hw))⟩
  · obtain ⟨v, rfl⟩ := Ψ.surjective v
    have ht : IsTangent v := by
      refine hφ.1.hom_ext ?_ ?_
      · rw [← ex_zero_left u, ← hΦ, ← hv, Category.assoc]; rfl
      · rw [Category.assoc, Over.w v, Over.w η[G']]
        show Spec.map _ ≫ Spec.map _ = 𝟙 _
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
    obtain ⟨w, hw, hwu⟩ := h1 v ht
    refine ⟨w, hd w v ht hw, fun w' hw' => hwu w' ?_⟩
    obtain ⟨v', ⟨hv', hw''⟩, -⟩ := h2 w'
    obtain rfl : v = v' := Ψ.injective (Over.OverMorphism.ext (deriv_unique hw' (hd w' v' hv' hw'')))
    exact hw''
end GlobalTheory.PointUnif
