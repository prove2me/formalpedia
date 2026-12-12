-- Prove2me | Theorems.hex_1d.hex_6a.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_hamming_4s1_delsarte_dual_separation_all_s
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_4s1_delsarte_dual_separation_all_s
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:14:49.205572+00:00
-- url     : https://prove2.me/theorems/1d6a7148-b417-5bd2-8aba-dc5c6aae780e
-- title:
--   Hamming 4s1 delsarte dual separation all s: Theorem 19 (UNIVERSAL DELSARTE LP SEPARATION ON `H(4s+1, 2)` FOR ALL `s >= 1`
-- statement:
--   Theorem 19 (UNIVERSAL DELSARTE LP SEPARATION ON `H(4s+1, 2)` FOR ALL `s >= 1`
--       AND UNIVERSAL DIVISIBILITY-CROSSING DUAL BOUND ON `H(v^2 - 1, v)` FOR ALL `v >= 3`):
--       (a) For EVERY `s >= 1` (`m = 4s + 1`):
--           - `dualPoly4s1 s i >= 0` for all `i`, vanishes at `i in {2s, 2s+1, 2s+2}`, and
--             `dualPoly4s1 s 0 = 4s*(4s+4)`;
--           - For ANY nonnegative inner distribution `a : Nat -> Int` (`a 0 = scale > 0`,
--             `sum a = B`) satisfying Delsarte `t = 2` constraints `ahat_1 = 0`, `2*ahat_2 = 0`,
--             and `0 <= ahat_m`, we unconditionally get `(4s + 4) * scale <= B` (strict `+2`
--             separation above Combinatorial LP = Rao = `4s + 2`), while the 1-point combinatorial LP
--             optimum violates Delsarte at `ahat_m = 1 + (4s+1)*(-1)^{2s+1} = -4s < 0`.
--       (b) For EVERY `v >= 3` (`m = v^2 - 1`, `k = v - 1`):
--           `v^2 * c_B(k) = (v - 1)*(v^2 - 2) > 0`, `c_0(k) = v*(v - 1)*(v^2 - v - 1)`,
--           and `B_{v-1}^*` strictly crosses the `v^2`-divisibility threshold `(v - 1)*v^2`
--           (whereas `N_Rao(v^2 - 1, v) < (v - 1)*v^2`), forcing integer run size `M >= v^3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_4s1_delsarte_dual_separation_all_s` from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2916-L3078

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_4s1_delsarte_dual_separation_all_s :
    (∀ s : Nat, 1 ≤ s →
      let m := 4 * s + 1
      (∀ i : Nat, 0 ≤ dualPoly4s1 s i) ∧
      dualPoly4s1 s 0 = 4 * (s : Int) * (4 * (s : Int) + 4) ∧
      dualPoly4s1 s (2 * s) = 0 ∧
      dualPoly4s1 s (2 * s + 1) = 0 ∧
      dualPoly4s1 s (2 * s + 2) = 0 ∧
      (1 + ((m : Int)) * altSign (2 * s + 1) = -(4 * (s : Int))) ∧
      (∀ (a : Nat → Int) (scale B : Int),
        a 0 = scale →
        (∀ i, i ≤ m → 0 ≤ a i) →
        sumInt (m + 1) a = B →
        sumInt (m + 1) (fun i => ((m : Int) - 2 * (i : Int)) * a i) = 0 →
        sumInt (m + 1) (fun i => (((m : Int) - 2 * (i : Int)) * ((m : Int) - 2 * (i : Int)) - (m : Int)) * a i) = 0 →
        0 ≤ sumInt (m + 1) (fun i => altSign i * a i) →
        (4 * (s : Int) + 4) * scale ≤ B)) ∧
    (∀ v : Int, 3 ≤ v →
      let m := v * v - 1
      let k := v - 1
      let cB_num := m * (m - 1) + (1 - 2 * k - 1) * m * v + k * (k + 1) * (v * v)
      let c0 := (m - k) * (m - k - 1)
      let rao := 1 + (v - 1) * m
      cB_num = (v - 1) * (v * v - 2) ∧
      0 < cB_num ∧
      c0 = v * (v - 1) * (v * v - v - 1) ∧
      rao < (v - 1) * (v * v) ∧
      ((v - 1) * (v * v)) * cB_num < (v * v) * c0) := by sorry
