-- Prove2me | solution 1 for GlobalTheory.MomOne.TwistMom.twisted_moments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:30:57.901429+00:00
-- url     : https://prove2.me/submissions/9a904d76-b445-47e4-8d9e-48da218582ef

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TwistedMeasureMomentsEqShiftedSeriesJets
import Theorems.hex_ad.hex_e2.Thm_GlobalTheory_MomOne_TwistMom_zc_natCast
import Theorems.hex_52.hex_b8.Thm_GlobalTheory_MomOne_TwistMom_continuous_zc
import Theorems.hex_13.hex_54.Thm_GlobalTheory_MomOne_TwistMom_norm_sub_one_lt_of_root
import Theorems.hex_f3.hex_9c.Thm_GlobalTheory_MomOne_TwistMom_continuous_redFun
import Theorems.hex_1e.hex_7b.Thm_GlobalTheory_MomOne_TwistMom_hasSum_coeff_iter
import Theorems.hex_6d.hex_fb.Thm_GlobalTheory_MomOne_TwistMom_DT_iter_sum
import Theorems.hex_23.hex_7a.Thm_GlobalTheory_MomOne_TwistMom_sS_pow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TwistMom
open GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.TwistMom
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (S : ℂ_[q]⟦X⟧) (ζ : ℂ_[q]) (n k : ℕ), Bdd S → ζ ^ (q ^ n) = 1 → ∃ f : C(ℤ_[q], ℂ_[q]), (∀ a, f a = ζ ^ (PadicInt.toZModPow n a).val * zc a ^ k) ∧ HasSum (fun m : ℕ => coeff m S * (fwdDiff (1 : ℤ_[q]))^[m] f 0) (constantCoeff (DT^[k] (shiftS ζ S))) := by
  intro q _ S ζ n k hS h
  have hζ := norm_sub_one_lt_of_root h
  refine ⟨⟨fun a => ζ ^ (PadicInt.toZModPow n a).val * zc a ^ k,
    (continuous_redFun n fun x => ζ ^ x.val).mul (continuous_zc.pow k)⟩, fun _ => rfl, ?_⟩
  have := hasSum_coeff_iter hζ hS k 0
  rw [coeff_zero_eq_constantCoeff] at this
  convert this using 3 with m
  rw [fwdDiff_iter_eq_sum_shift, sS_pow_eq, DT_iter_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (0 : ℤ_[q]) + j • (1 : ℤ_[q]) = (j : ℤ_[q]) := by simp
  rw [e]
  simp only [ContinuousMap.coe_mk, map_natCast, ZMod.val_natCast, zc_natCast]
  rw [← pow_eq_pow_mod j h]
  simp
  ring
end GlobalTheory.MomOne.TwistMom
