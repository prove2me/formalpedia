-- Prove2me | solution 1 for GlobalTheory.PointUnif.finrank_eigenSub_diagRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:00:36.324668+00:00
-- url     : https://prove2.me/submissions/72882e67-2ac7-48a9-88eb-48353b493ff3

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
import Theorems.hex_6e.hex_a3.Thm_GlobalTheory_PointUnif_isSplitting_embeddings
import Theorems.hex_73.hex_96.Thm_GlobalTheory_PointUnif_diagRep_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open GlobalTheory.EigenSplit
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.PointUnif
theorem _root_.solution {g : ℕ} (ty : Fin g → (E →+* ℂ)) (φ : E →+* ℂ) :
    Module.finrank ℂ (eigenSub (diagRep ty) (φ.comp (algebraMap (𝓞 E) E))) = Nat.card {i // ty i = φ} := by
  classical
  have hz : ∀ z ∈ eigenSub (diagRep ty) (φ.comp (algebraMap (𝓞 E) E)), ∀ i, ty i ≠ φ → z i = 0 := by
    intro z hz i hi
    by_contra h0
    refine hi ((isSplitting_embeddings (E := E)).injective (RingHom.ext fun a => ?_))
    exact mul_right_cancel₀ h0 (congrFun (mem_eigenSub.1 hz a) i)
  let r : eigenSub (diagRep ty) (φ.comp (algebraMap (𝓞 E) E)) →ₗ[ℂ] ({i // ty i = φ} → ℂ) :=
    (LinearMap.funLeft ℂ ℂ Subtype.val).comp (Submodule.subtype _)
  have hr : Function.Bijective r := by
    refine ⟨(injective_iff_map_eq_zero r).2 fun z h => Subtype.ext (funext fun i => ?_), fun w => ?_⟩
    · by_cases hi : ty i = φ
      · exact congrFun h ⟨i, hi⟩
      · exact hz _ z.2 i hi
    · refine ⟨⟨fun i => if h : ty i = φ then w ⟨i, h⟩ else 0, mem_eigenSub.2 fun a => funext fun i => ?_⟩,
        funext fun i => dif_pos i.2⟩
      rw [diagRep_apply]
      by_cases hi : ty i = φ
      · simp [hi]
      · simp [hi]
  rw [(LinearEquiv.ofBijective r hr).finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
end GlobalTheory.PointUnif
