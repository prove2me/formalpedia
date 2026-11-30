-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:15:51.471077+00:00
-- url     : https://prove2.me/submissions/f4e5f8ce-ee43-4151-89f5-3907a2fba56d

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (s r : ℕ) (La γ : ℝ) (hr : 9 ≤ r) (hs : 2 * s + 1 ≤ r) (hLa : 0 ≤ La) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ Real.exp (-(La / (4 * ((r : ℝ) + 1))))) :
    (Real.exp (1 / ((r : ℝ) + 1) ^ 2) * Real.exp (2 / ((r : ℝ) + 1) ^ 2) ^ s * Real.exp (2 / ((r : ℝ) + 1) ^ 2) ^ s * γ) ^
      (r - 1) ≤ Real.exp (2 - La / 5) := by
  have hr9 : (9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hk : (10 : ℝ) ≤ (r : ℝ) + 1 := by linarith
  set k : ℝ := (r : ℝ) + 1 with hkdef
  have hsr : 2 * (s : ℝ) + 1 ≤ k - 1 := by
    have : ((2 * s + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs
    push_cast at this
    linarith
  have hn : ((r - 1 : ℕ) : ℝ) = k - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hb : Real.exp (1 / k ^ 2) * Real.exp (2 / k ^ 2) ^ s * Real.exp (2 / k ^ 2) ^ s * γ ≤
      Real.exp (1 / k ^ 2 + s * (2 / k ^ 2) + s * (2 / k ^ 2) - La / (4 * k)) := by
    rw [← Real.exp_nat_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hγ (by positivity)
  have hb0 : 0 ≤ Real.exp (1 / k ^ 2) * Real.exp (2 / k ^ 2) ^ s * Real.exp (2 / k ^ 2) ^ s * γ := by positivity
  refine (pow_le_pow_left₀ hb0 hb (r - 1)).trans ?_
  rw [← Real.exp_nat_mul, hn]
  apply Real.exp_le_exp.mpr
  have hk0 : 0 < k := by linarith
  have e1 : (k - 2) * (1 / k ^ 2 + s * (2 / k ^ 2) + s * (2 / k ^ 2) - La / (4 * k)) =
      (k - 2) * (4 * s + 1) / k ^ 2 - (k - 2) * La / (4 * k) := by
    field_simp
    ring
  rw [e1]
  have h1 : (k - 2) * (4 * s + 1) / k ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : La / 5 ≤ (k - 2) * La / (4 * k) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
