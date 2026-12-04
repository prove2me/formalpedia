-- Prove2me | solution 1 for ConfoundPromo.LongRun.theorem_1_upper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:33:37.258861+00:00
-- url     : https://prove2.me/submissions/194943f8-c050-4393-b4e7-7c6c0d71d861

import Mathlib
import Definitions.hex_cf.hex_40.Def_ConfoundPromo_LongRun_Model
import Theorems.hex_f7.hex_41.Thm_ConfoundPromo_LongRun_theorem_1
namespace ConfoundPromo.LongRun

open Finset

/-- Theorem 1 (p. 19), upper-bound half: for every ε > 0 there is T₀ such that for all T ≥ T₀ the
average consumer surplus of any valid signal, any valid promotion policy and any myopic pricing
policy is at most co(W^C)(μ0) + ε. -/
theorem _root_.solution (M : Market) (hM : M.Standing) (μ0 : ℝ) (hμ0 : μ0 ∈ Set.Icc (0 : ℝ) 1) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → 0 < T →
      ∀ (n : ℕ) (sig : Signal n) (α : Promo n T) (π : Pricing n T),
        sig.IsValid → α.IsValid → IsMyopic M μ0 sig α π →
        surplusT M μ0 sig α π / T ≤ co (WC M) μ0 + ε := by
  first
  | exact (fun ε => (fun hh1 => ((((ConfoundPromo.LongRun.theorem_1 M hM μ0 hμ0)).1 ε) hh1)))
  | (intros; exact (fun ε => (fun hh1 => ((((ConfoundPromo.LongRun.theorem_1 M hM μ0 hμ0)).1 ε) hh1))))
  | (apply ConfoundPromo.LongRun.theorem_1 <;> first | assumption | infer_instance)

end ConfoundPromo.LongRun
