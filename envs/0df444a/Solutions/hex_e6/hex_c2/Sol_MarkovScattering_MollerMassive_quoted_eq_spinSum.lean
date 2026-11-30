-- Prove2me | solution 1 for MarkovScattering.MollerMassive.quoted_eq_spinSum
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:26:13.467241+00:00
-- url     : https://prove2.me/submissions/cf5a8af7-4e1a-4a51-be92-a36bf5e6566f

import Theorems.hex_bc.hex_31.Thm_MarkovScattering_MollerMassive_spinSum_eq
import Definitions.hex_a9.hex_16.Def_MarkovScattering_MollerHelicityTable
open MarkovScattering.MollerMassive MarkovScattering.MollerObservables
namespace MarkovScattering.MollerObservables
variable {s t u : ℝ}
theorem returnOdds_eq (hs : s + t + u = 0) (ht : t < 0) (hu : u < 0) :
    returnOdds (-t) (-u) = s ^ 2 / (t * u) := by
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  have : s = -(t + u) := by linarith
  subst this
  unfold returnOdds
  field_simp
  ring

/-- Theorem 2(a): `r = t/u`. -/
theorem wordRatio_eq : wordRatio (-t) (-u) = t / u := by
  unfold wordRatio
  rw [neg_div_neg_eq]

/-- Theorem 2(a): `R = r + 2 + 1/r` with `r = t/u > 0`. -/
theorem returnOdds_eq_ratio (ht : t < 0) (hu : u < 0) :
    returnOdds (-t) (-u) = wordRatio (-t) (-u) + 2 + 1 / wordRatio (-t) (-u) := by
  rw [wordRatio_eq]
  have ht' : t ≠ 0 := ht.ne
  have hu' : u ≠ 0 := hu.ne
  unfold returnOdds
  field_simp
  ring

theorem wordRatio_pos (ht : t < 0) (hu : u < 0) : 0 < wordRatio (-t) (-u) := by
  rw [wordRatio_eq]; exact div_pos_of_neg_of_neg ht hu
end MarkovScattering.MollerObservables

theorem solution {p m θ : ℝ} (hp : 0 < p) (h0 : 0 < θ) (hπ : θ < Real.pi) :
    quotedSpin (cmS p m) (cmT p θ) (cmU p θ) m =
      spinSum (m ^ 2 / p ^ 2) (returnOdds (-cmT p θ) (-cmU p θ)) (wordRatio (-cmT p θ) (-cmU p θ)) := by
  have hsx : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcx : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have ht : cmT p θ < 0 := by unfold cmT; nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) (mul_pos hsx hsx)]
  have hu : cmU p θ < 0 := by unfold cmU; nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) (mul_pos hcx hcx)]
  have hC : 4 * p ^ 2 + cmT p θ + cmU p θ = 0 := by
    unfold cmT cmU
    have := Real.sin_sq_add_cos_sq (θ / 2)
    linear_combination (-4 * p ^ 2) * this
  have hR := returnOdds_eq hC ht hu
  have hrr := returnOdds_eq_ratio ht hu
  have hrpos := wordRatio_pos ht hu
  rw [spinSum_eq (by positivity) hrpos hrr, hR]
  have hx := Real.sin_sq_add_cos_sq (θ / 2)
  have hp' : p ≠ 0 := hp.ne'
  have hs' : Real.sin (θ / 2) ^ 2 ≠ 0 := by positivity
  have hc' : Real.cos (θ / 2) ^ 2 ≠ 0 := by positivity
  unfold quotedSpin cmS cmT cmU
  have hy : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by linarith
  rw [hy] at hc' ⊢
  generalize Real.sin (θ / 2) ^ 2 = x at hs' hc' ⊢
  have hm : (1 - x) ≠ 0 := hc'
  field_simp
  ring
