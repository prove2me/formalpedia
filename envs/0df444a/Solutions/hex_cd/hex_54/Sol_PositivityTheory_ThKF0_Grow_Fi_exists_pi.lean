-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Fi.exists_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:43:35.673266+00:00
-- url     : https://prove2.me/submissions/1b284f09-bd19-4690-bbf2-ec46fe09178e

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
import Theorems.hex_bf.hex_e6.Thm_P2M_PositivityTheory_ThKF0_Grow_Fi_Int__nsmul_8c8fe64a0443
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_2d.hex_4b.Thm_GlobalTheory_AdLat_OpenLat_exists_nsmul_adele
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Fi
open scoped Matrix NNReal ENNReal Classical Pointwise
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Grow.Fi
theorem _root_.solution (U : Set (κ → Af F)) (hU : U ∈ 𝓝 (0 : κ → Af F)) :
    ∃ N : ℕ, 0 < N ∧ ∀ M, N ∣ M → ∀ a : κ → Af F, (∀ i, Int' (a i)) → M • a ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, -, t, ht, hI⟩ := hU
  choose N hN h using fun i => GlobalTheory.AdLat.OpenLat.exists_nsmul_adele F (t i) (ht i)
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun M hM a ha => hI fun i _ => ?_⟩
  obtain ⟨k, rfl⟩ := (Finset.dvd_prod_of_mem N (Finset.mem_univ i)).trans hM
  rw [Pi.smul_apply, mul_smul]
  exact h i _ ((ha i).nsmul k)
end PositivityTheory.ThKF0.Grow.Fi
