-- Prove2me | solution 1 for GlobalTheory.OnePlace.Unr.exists_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:14.661067+00:00
-- url     : https://prove2.me/submissions/e55046eb-507b-4dd2-ac2e-b8753937e8d9

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralWOfMulEqOne
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardSeriesBConditionsLargePrime
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralOrbitSeries
import Definitions.hex_f8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdjointSubstLogarithmsIntoParametersOfLogExponen
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_OnePlace_Unr_frob_mem_kur
import Theorems.hex_3b.hex_9f.Thm_Formalism_L2_Th1_D_kurFrob
import Theorems.hex_49.hex_a5.Thm_GlobalTheory_CompareInert_mem_Wp_of_kur
import Theorems.hex_fe.hex_91.Thm_GlobalTheory_CompareInert_norm_l_lt
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_UnitModel_norm_le_one_of_mem_Wp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta GlobalTheory.ThStr GlobalTheory.ThBe0 MvPowerSeries
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D Formalism.L2.Th1.D.Pair
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 DivAB d1 swap2 in3 UnrOK IsLawOfLog)
open GlobalTheory.CompareInert (mem_Wp_of_kur Wp_subset_Kur exists_pow_norm_le norm_l_lt)
open GlobalTheory GlobalTheory.OnePlace GlobalTheory.OnePlace.Unr
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.OnePlace.Unr
theorem _root_.solution (h5 : 5 ≤ l) {σ : ℂ_[l] →+* ℂ_[l]} (hσ : IsFrob σ) :
    ∃ τ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l, (∀ x, (MaximalUnramifiedExtension l).subtype (τ x) = σ ((MaximalUnramifiedExtension l).subtype x)) ∧ UnrOK (MaximalUnramifiedExtension l) l τ := by
  refine ⟨(σ.comp (MaximalUnramifiedExtension l).subtype).codRestrict (MaximalUnramifiedExtension l) fun x => frob_mem_kur hσ x.2, fun _ => rfl, ?_⟩
  obtain ⟨τ0, ⟨h1, h2, h3, h4, -⟩, -⟩ := Formalism.L2.Th1.D.kurFrob l (by omega)
  refine ⟨h1, h2, h3, h4, fun a ha => ?_⟩
  obtain ⟨y, hy, e⟩ := hσ.lift a (mem_Wp_of_kur a.2 ha)
  show ‖σ (a : ℂ_[l]) - (a : ℂ_[l]) ^ l‖ ≤ _
  rw [e, add_sub_cancel_left, norm_mul, Formalism.L2.G.Pend.norm_p_C]
  exact mul_le_of_le_one_right (by positivity) (GlobalTheory.UnitModel.norm_le_one_of_mem_Wp hy)
end GlobalTheory.OnePlace.Unr
