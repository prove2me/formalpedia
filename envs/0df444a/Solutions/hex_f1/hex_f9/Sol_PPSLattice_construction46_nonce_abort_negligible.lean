-- Prove2me | solution 1 for PPSLattice.construction46_nonce_abort_negligible
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:57:13.721619+00:00
-- url     : https://prove2.me/submissions/7e798062-fd44-4847-9be1-7bf996cf2c4a

import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Theorems.hex_90.hex_51.Thm_PPSLattice_construction46_guess_abort_bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

open Filter Asymptotics
open scoped Topology


private theorem polynomial_eval_le_monomial (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simpa [Finset.mem_range] using hi))

/-- Polynomially many trials of a probability at most `2⁻λ` incur negligible loss. -/
theorem polynomial_times_inverse_pow_two_negligible (p : Polynomial ℕ) :
    NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro c hc
  let d := p.natDegree
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) + c) hlog
  have hScaled := hLittle.const_mul_left ((p.eval 1 : ℕ) : ℝ)
  have he := hScaled.eventuallyLE.filter_mono tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl1)
  have hExp : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
    simpa only [Real.rpow_natCast] using (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
      (lam : ℝ)).symm
  have h := hN lam (le_trans (le_max_left _ _) hlam)
  change ‖((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ ((d : ℝ) + c)‖ ≤
    ‖Real.exp (Real.log 2 * (lam : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hExp, Real.rpow_add hlpos, Real.rpow_natCast, ← mul_assoc] at h
  have hPower : 0 < (lam : ℝ) ^ c := Real.rpow_pos_of_pos hlpos c
  have hTwo : 0 < (2 : ℝ) ^ lam := by positivity
  rw [Real.rpow_neg hlpos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  change (((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹) * (lam : ℝ)^c ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hTwo).mpr
  have hp : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ d := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  simpa using (mul_le_mul_of_nonneg_right hp hPower.le).trans h



/-- Hybrids 0–1 and 11–12 have negligible distance in either published PPS
experiment, with the exact adaptive-query and collision rules. -/
theorem _root_.solution (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (b : Bool) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsGuess payload (construction46 P K sC H F G) A lam b) true).toReal -
        ((ppsGuessAbortNonce payload (construction46 P K sC H F G) A lam b) true).toReal| := by
  refine ⟨fun _ => abs_nonneg _, ?_⟩
  intro c hc
  obtain ⟨start,hstart⟩ := (polynomial_times_inverse_pow_two_negligible A.p).2 c hc
  refine ⟨start, fun lam hlam => ?_⟩
  let old := ppsGuess payload (construction46 P K sC H F G) A lam b
  let cut := ppsGuessAbortNonce payload (construction46 P K sC H F G) A lam b
  let error := ((A.p.eval lam : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)^lam)⁻¹
  obtain ⟨hMono,hBound⟩ := construction46_guess_abort_bounds P K sC H F G payload A lam b
  change cut true ≤ old true at hMono
  change old true ≤ cut true + error at hBound
  have hError : error ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hPmf : cut true + error ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨cut.apply_ne_top _,hError⟩
  have hReal := (ENNReal.toReal_le_toReal (old.apply_ne_top _) hPmf).2 hBound
  rw [ENNReal.toReal_add (cut.apply_ne_top _) hError] at hReal
  have hLo := (ENNReal.toReal_le_toReal (cut.apply_ne_top _) (old.apply_ne_top _)).2 hMono
  have hE : error.toReal = ((A.p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹ := by
    simp [error, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change |(old true).toReal - (cut true).toReal| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hLo)]
  exact (show (old true).toReal - (cut true).toReal ≤ error.toReal by linarith).trans
    (hE ▸ hstart lam hlam)

end PPSLattice

#print axioms solution
