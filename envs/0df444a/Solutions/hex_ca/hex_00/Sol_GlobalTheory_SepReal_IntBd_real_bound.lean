-- Prove2me | solution 1 for GlobalTheory.SepReal.IntBd.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:08:03.93897+00:00
-- url     : https://prove2.me/submissions/004d2016-658a-4241-a4b0-27d0f9264a29

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_0d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLaws
import Theorems.hex_f4.hex_d9.Thm_GlobalTheory_SepReal_IntBd_rpow_neg_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.IntBd
variable {m : ℕ} {ε : Fin m → Bool}
namespace GlobalTheory.SepReal.IntBd
theorem _root_.solution (n : ℕ) {x c s β : ℝ} (hc : 1 ≤ c) (hxc : c ≤ x) (hs : 0 < s) (hβ : 0 < β) (hsx : s ≤ β * x)
    (hβ2 : β ^ 2 ≤ (n : ℝ) + 1 + 2 * c ^ 2) :
    x ^ (-(40 * ((n : ℝ) + 1) ^ 2)) ≤
      (3 * ((n : ℝ) + 1)) ^ ((4 * (n : ℝ) ^ 2 + 1) / 2) * c ^ (-(2 * (n : ℝ) + 7)) * s ^ (-(4 * (n : ℝ) ^ 2 + 1)) := by
  set A : ℝ := 4 * (n : ℝ) ^ 2 + 1 with hA
  set R : ℝ := 40 * ((n : ℝ) + 1) ^ 2 - A with hR
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  have hA0 : 0 ≤ A := by positivity
  have hR0 : 0 ≤ R := by rw [hR, hA]; nlinarith [sq_nonneg (n : ℝ)]
  have hsplit : x ^ (-(40 * ((n : ℝ) + 1) ^ 2)) = x ^ (-A) * x ^ (-R) := by
    rw [← Real.rpow_add hx0]; congr 1; rw [hR]; ring
  have h1 : x ^ (-A) ≤ s ^ (-A) * β ^ A := by
    have hsb : s / β ≤ x := by rw [div_le_iff₀ hβ]; linarith [mul_comm β x]
    calc x ^ (-A) ≤ (s / β) ^ (-A) := rpow_neg_anti (div_pos hs hβ) hsb hA0
      _ = s ^ (-A) * β ^ A := by
        rw [Real.div_rpow hs.le hβ.le, Real.rpow_neg hβ.le, div_inv_eq_mul]
  have h2 : x ^ (-R) ≤ c ^ (-R) := rpow_neg_anti hc0 hxc hR0
  have h3 : β ^ A ≤ (3 * ((n : ℝ) + 1)) ^ (A / 2) * c ^ A := by
    have e1 : β ^ A = (β ^ 2) ^ (A / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hβ.le]; congr 1; ring
    have e2 : c ^ A = (c ^ 2) ^ (A / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hc0.le]; congr 1; ring
    rw [e1, e2, ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have : 1 ≤ c ^ 2 := by nlinarith
    nlinarith
  have h4 : c ^ A * c ^ (-R) ≤ c ^ (-(2 * (n : ℝ) + 7)) := by
    rw [← Real.rpow_add hc0]
    apply Real.rpow_le_rpow_of_exponent_le hc
    rw [hR, hA]; nlinarith [sq_nonneg (n : ℝ)]
  have hsA : 0 ≤ s ^ (-A) := by positivity
  calc x ^ (-(40 * ((n : ℝ) + 1) ^ 2)) = x ^ (-A) * x ^ (-R) := hsplit
    _ ≤ (s ^ (-A) * β ^ A) * c ^ (-R) := by gcongr
    _ ≤ (s ^ (-A) * ((3 * ((n : ℝ) + 1)) ^ (A / 2) * c ^ A)) * c ^ (-R) := by gcongr
    _ = (3 * ((n : ℝ) + 1)) ^ (A / 2) * (c ^ A * c ^ (-R)) * s ^ (-A) := by ring
    _ ≤ (3 * ((n : ℝ) + 1)) ^ (A / 2) * c ^ (-(2 * (n : ℝ) + 7)) * s ^ (-A) := by gcongr
end GlobalTheory.SepReal.IntBd
