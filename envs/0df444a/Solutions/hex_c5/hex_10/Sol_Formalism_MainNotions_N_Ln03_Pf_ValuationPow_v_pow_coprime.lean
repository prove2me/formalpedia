-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.ValuationPow.v_pow_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:52:44.506363+00:00
-- url     : https://prove2.me/submissions/f5916c4d-563d-416d-82fe-8f3160c65060

import Mathlib
import Definitions.hex_51.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_VSumPowNonneg
import Theorems.hex_b3.hex_d5.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nat_eq_zero
import Theorems.hex_d0.hex_16.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_nonneg_of
import Theorems.hex_a4.hex_bd.Thm_Formalism_MainNotions_N_Ln03_Pf_ValuationPow_v_pow_sub_one_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
private theorem pow_sub_one_eq_sub_one_mul_geom_sum (w : LL) (n : ℕ) :
    w ^ n - 1 = (w - 1) * ∑ j ∈ Finset.range n, w ^ j := by
  first
  | exact (mul_geom_sum w n).symm
  | (rw [mul_comm]; exact (geom_sum_mul w n).symm)
private theorem geom_sum_sub_card_eq_sum_pow_sub_one (w : LL) (n : ℕ) :
    (∑ j ∈ Finset.range n, w ^ j) - (n : LL) = ∑ j ∈ Finset.range n, (w ^ j - 1) := by
  first
  | (rw [Finset.sum_sub_distrib]; simp)
  | simp [Finset.sum_sub_distrib]
private theorem le_val_sum_range_of_forall_lt (g : WithTop ℚ) (f : ℕ → LL) (n : ℕ) (h : ∀ j, j < n → g ≤ v (f j)) :
    g ≤ v (∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact le_trans (le_min (ih (fun j hj => h j (by omega))) (h n (by omega)))
      (AddValuation.map_add v _ _)
private theorem val_eq_of_val_lt_val_sub (x y : LL) (h : v y < v (x - y)) : v x = v y := by
  have h1 : v y ≤ v x := by
    have h3 := AddValuation.map_add v (x - y) y
    rw [sub_add_cancel] at h3
    exact le_trans (le_min h.le le_rfl) h3
  have h2 := AddValuation.map_add v x (-(x - y))
  rw [AddValuation.map_neg, show x + -(x - y) = y by ring] at h2
  rcases min_le_iff.mp h2 with h4 | h4
  · exact le_antisymm h4 h1
  · exact absurd h4 (not_le.mpr h)
private theorem val_sub_one_le_val_geom_sum_sub_card (w : LL) (hw : (0 : WithTop ℚ) ≤ v w) (n : ℕ) :
    v (w - 1) ≤ v ((∑ j ∈ Finset.range n, w ^ j) - (n : LL)) := by
  rw [geom_sum_sub_card_eq_sum_pow_sub_one]
  exact le_val_sum_range_of_forall_lt v (v (w - 1)) (fun j => w ^ j - 1) n
    (fun j _ => v_pow_sub_one_ge v w hw j)
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ValuationPow
open Finset
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))
namespace Formalism.MainNotions.N.Ln03.Pf.ValuationPow
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hvp : 0 < v (p : LL)) (w : LL) (hw : 0 < v (w - 1))
    (m : ℕ) (hm : ¬ p ∣ m) : v (w ^ m - 1) = v (w - 1) := by
  have hw0 : (0 : WithTop ℚ) ≤ v w := v_nonneg_of v w hw
  have hm0 : v (m : LL) = 0 := v_nat_eq_zero v p hp hvp m hm
  have hlt : v (m : LL) < v ((∑ j ∈ Finset.range m, w ^ j) - (m : LL)) := by
    rw [hm0]; exact lt_of_lt_of_le hw (val_sub_one_le_val_geom_sum_sub_card v w hw0 m)
  have hS : v (∑ j ∈ Finset.range m, w ^ j) = 0 := (val_eq_of_val_lt_val_sub v _ _ hlt).trans hm0
  rw [pow_sub_one_eq_sub_one_mul_geom_sum w m, AddValuation.map_mul, hS, add_zero]
end Formalism.MainNotions.N.Ln03.Pf.ValuationPow
