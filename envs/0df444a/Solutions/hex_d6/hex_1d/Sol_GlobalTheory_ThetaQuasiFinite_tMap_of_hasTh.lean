-- Prove2me | solution 1 for GlobalTheory.ThetaQuasiFinite.tMap_of_hasTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:08:53.881021+00:00
-- url     : https://prove2.me/submissions/5f873ddc-418a-4ee6-9643-3ca767e8b29a

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ad.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteFibrePoints
import Definitions.hex_d4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelObjectPullbackLevelPowerCalculus
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomLift
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatrices
import Definitions.hex_8d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesShapeComplex
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_1d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsCycAway
import Theorems.hex_5a.hex_6c.Thm_GlobalTheory_ThetaQuasiFinite_exists_spMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_FamGlue_exists_spMap
import Theorems.hex_59.hex_34.Thm_GlobalTheory_FrameCmp_exists_spMap
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_5f.hex_fe.Thm_GlobalTheory_LevCover_exists_spMap
import Theorems.hex_02.hex_85.Thm_GlobalTheory_LevelFibre_exists_spMap
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_51.hex_83.Thm_GlobalTheory_Reg_CellChart_exists_spMap
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_1a.hex_6a.Thm_GlobalTheory_SqZero_exists_spMap
import Theorems.hex_e3.hex_ea.Thm_GlobalTheory_T_exists_theta_family_from_very_dense_points
import Theorems.hex_1d.hex_be.Thm_GlobalTheory_T_thetaLevelPullback_id_comp_cancel
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ZM_CoordChart_exists_spMap
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_29.hex_85.Thm_GlobalTheory_ZM_OpenFamily_exists_spMap
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap
import Theorems.hex_9a.hex_8b.Thm_GlobalTheory_ZM_UnivProp_exists_spMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.SiegLev
noncomputable section
open GlobalTheory GlobalTheory.ThetaQuasiFinite
open GlobalTheory.SharpShape GlobalTheory.CechPic
variable {h g : ℕ}
namespace GlobalTheory.ThetaQuasiFinite
theorem _root_.solution (hL : Out.Laws) (hL2 : Out.Laws2) (J : Type) [Finite J]
    (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ n : ℕ) (hn : n.Prime) (hodd : Odd n) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (K : Type) [Field K] [IsAlgClosed K]
      (s : Sp K ⟶ Sp o) (t t' : TObj g ((n ^ j) ^ 2) J b s) (v : Ix g ((n ^ j) ^ 2) → K),
      t.Shape Mat κ → t'.Shape Mat κ → t.HasTh (𝟙 _) v → t'.HasTh (𝟙 _) v → TMap t' t (𝟙 _) := by
  obtain ⟨j₀, H⟩ := GlobalTheory.T.exists_theta_family_from_very_dense_points hL hL2 g J Mat κ n hn hodd
  refine ⟨j₀, fun j hj o _ b K _ _ s t t' v h1 h1' h2 h2' => ?_⟩
  have hid : spMap (RingHom.id K) = 𝟙 (Sp K) := Spec.map_id (CommRingCat.of K)
  obtain ⟨em, hem⟩ := exists_spMap s
  obtain rfl : s = spMap (RingHom.id K) ≫ spMap em := by rw [hid, Category.id_comp, hem]
  have hvd : VeryDense (objPrimes b Mat κ em v) := by
    intro q f hq hf
    have hq0 : q = ⊥ := (Ideal.eq_bot_or_top q).resolve_right hq.ne_top
    subst hq0
    refine ⟨⊥, ⟨K, inferInstance, inferInstance, RingHom.id K, t, ?_, h1, h2⟩, hq, le_rfl, hf⟩
    exact (RingHom.injective_iff_ker_eq_bot _).1 (RingHom.id K).injective
  obtain ⟨t₀, -, h₀⟩ := H j hj o b K em v hvd
  have m := h₀ K (RingHom.id K) t h1 h2
  have m' := h₀ K (RingHom.id K) t' h1' h2'
  refine ((GlobalTheory.T.thetaLevelPullback_id_comp_cancel o g _ J b _ _ _ _ _ _ t₀ t t').2 _ (𝟙 _) m).2 ?_
  rwa [Category.id_comp]
end GlobalTheory.ThetaQuasiFinite
