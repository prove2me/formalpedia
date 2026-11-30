-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.shiftS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:45.405175+00:00
-- url     : https://prove2.me/submissions/c1169308-99a7-466d-b440-5641d63a8084

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_18.hex_af.Thm_GlobalTheory_MomOne_Shift_coeff_shiftS
import Theorems.hex_64.hex_a4.Thm_GlobalTheory_MomOne_Shift_summable_norm_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Shift
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) {f g : ℂ_[q]⟦X⟧} (hf : Bdd f) (hg : Bdd g) :
    shiftS ζ (f * g) = shiftS ζ f * shiftS ζ g := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨B', hB'⟩ := hg
  ext n
  simp only [coeff_shiftS, PowerSeries.coeff_mul]
  have hprod : ∀ p : ℕ × ℕ, (∑' m, coeff m f * coeff p.1 (sS ζ ^ m)) * (∑' m, coeff m g * coeff p.2 (sS ζ ^ m)) =
      ∑' m, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
        (coeff x.1 f * coeff p.1 (sS ζ ^ x.1)) * (coeff x.2 g * coeff p.2 (sS ζ ^ x.2)) := fun p =>
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_term (a := fun m => coeff m f) h hB p.1)
      (summable_norm_term (a := fun m => coeff m g) h hB' p.2)
  have hsum : ∀ p : ℕ × ℕ, Summable fun m => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m,
      (coeff x.1 f * coeff p.1 (sS ζ ^ x.1)) * (coeff x.2 g * coeff p.2 (sS ζ ^ x.2)) := fun p =>
    (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (summable_norm_term (a := fun m => coeff m f) h hB p.1)
      (summable_norm_term (a := fun m => coeff m g) h hB' p.2)).of_norm
  rw [Finset.sum_congr rfl (fun p _ => hprod p), ← Summable.tsum_finsetSum (fun p _ => hsum p)]
  refine tsum_congr fun m => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← hx', pow_add, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring
end GlobalTheory.MomOne.Shift
