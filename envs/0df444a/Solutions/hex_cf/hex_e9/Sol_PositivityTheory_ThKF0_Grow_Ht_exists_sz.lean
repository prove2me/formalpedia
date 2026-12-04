-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.Ht.exists_sz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:48.179567+00:00
-- url     : https://prove2.me/submissions/f201ff34-8236-4d15-8914-699af85b9378

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_f6.hex_cb.Thm_PositivityTheory_ThKF0_Grow_Ht_Sz_mono
import Theorems.hex_1e.hex_44.Thm_PositivityTheory_ThKF0_Grow_Ht_exists_den
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.ThKF0.Grow.Ht
theorem _root_.solution {ι : Type} [Fintype ι] (a : ι → AF F) : ∃ (m : ℕ) (c : ℝ), 1 ≤ m ∧ 0 ≤ c ∧ ∀ i, Sz m c (a i) := by
  choose m hm hv using fun i => exists_den (a i)
  refine ⟨∏ i, m i, ∑ i, ‖evH (a i)‖, Nat.succ_le_of_lt (Finset.prod_pos fun i _ => hm i), by positivity, fun i =>
    Sz.mono (m := m i) ⟨le_rfl, hv i⟩ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ?_⟩
  exact Finset.single_le_sum (f := fun i => ‖evH (a i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
end PositivityTheory.ThKF0.Grow.Ht
