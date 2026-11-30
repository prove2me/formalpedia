-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.inK_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:36:26.676958+00:00
-- url     : https://prove2.me/submissions/a47ef7fa-ab1b-43ae-8c7a-c3f0e5de6d50

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_76.hex_88.Thm_GlobalTheory_ZJ_GenericInv_le_comp
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {C : Charts G.left} {a} {Y Y' : Over S} (m : Y' ⟶ Y) {k : Y ⟶ G} (h : C.InK a k) :
    C.InK a (m ≫ k) := by
  obtain ⟨h, h₁, e⟩ := h
  have e₁ : (1 : Y' ⟶ G).left = m.left ≫ (1 : Y ⟶ G).left := by
    rw [← Over.comp_left, MonObj.comp_one]
  refine ⟨le_comp m h, e₁ ▸ m.left.preimage_mono h₁, fun j hj => ?_⟩
  rw [← appTop_appLE m.left k.left (m ≫ k).left rfl _ h, ← appTop_appLE m.left _ _ e₁ _ h₁, e j hj]
end GlobalTheory.ZJ.GenericInv
