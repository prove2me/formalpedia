-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.eq_zero_of_wtAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:09:04.160037+00:00
-- url     : https://prove2.me/submissions/406ef0b2-d229-483c-8c3b-4b6a4fe602d5

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_02.hex_ad.Thm_GlobalTheory_LevelExpansion_act_mem
import Theorems.hex_e6.hex_9a.Thm_GlobalTheory_LinDescent_gs_zero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3a.hex_eb.Thm_GlobalTheory_WeightVal_eq_zero_of_stalk_sum
import Theorems.hex_ae.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_fsum
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G B : Over S} [GrpObj G] [GrpObj B]
  {q : G ⟶ B} {i : splitTorus S X ⟶ G}
namespace GlobalTheory.LevelExpansion
theorem _root_.solution [IsMonHom q] (hi : IsPullback i (toUnit _) q η[B]) {V : B.left.Opens} (s : Finset X)
    (a : X → Γ(G.left, q.left ⁻¹ᵁ V)) (ha : ∀ χ, WtAt i (q.left ⁻¹ᵁ V) (a χ) χ) (hs : ∑ χ ∈ s, a χ = 0) :
    ∀ χ ∈ s, a χ = 0 := by
  refine WeightVal.eq_zero_of_stalk_sum X G s a fun w hw => ?_
  have hm := act_mem hi (fst (splitTorus S X) G) (snd _ _) w hw
  have E := congrArg (gs ((fst (splitTorus S X) G ≫ i) * snd _ _).left w _) hs
  rw [DVR.gs_fsum _ w _ hm, LinDescent.gs_zero _ w _ hm] at E
  refine Eq.trans (Finset.sum_congr rfl fun χ _ => ?_) E
  rw [ha χ _ _ _ w hw]
  refine congrArg (· * _) ((gs_pull (𝟙 _) (fst (splitTorus S X) G).left w ⊤ trivial _).trans ?_)
  rw [Category.id_comp]
end GlobalTheory.LevelExpansion
