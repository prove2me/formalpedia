-- Prove2me | Theorems.hex_19.hex_0d.Thm_Airr_8DCR4W_DerandSunflowerSharp_biased_krawtchouk_pascal_gap
-- name    : Airr_8DCR4W.DerandSunflowerSharp.biased_krawtchouk_pascal_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:59:01.738354+00:00
-- url     : https://prove2.me/theorems/190d3290-f8fa-5435-8648-e80375ae1f92
-- title:
--   Biased krawtchouk pascal gap: **Universal Biased Pascal Gap Identity (all `a, b, n, k : Nat`, 0 Classical.choice!):**
-- statement:
--   **Universal Biased Pascal Gap Identity (all `a, b, n, k : Nat`, 0 Classical.choice!):**
--       `(a + b) * biasedSum a b n k = b * biasedSum a b (n + 1) k + binom n k * a^(k + 1)`.
--       Dividing by `b^(k + 1)` with `q = a / (a + b)` gives the exact biased Pascal gap:
--       `M_k(r - 1, q) / (1 - q) = M_k(r, q) + C(r - 1, k) * (q / (1 - q))^(k + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8DCR4W.DerandSunflowerSharp.biased_krawtchouk_pascal_gap` from `lean/DerandSunflowerSharp.lean` (`ARR-2026-4AFZZAA4FM8DCR4W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean#L613-L639

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem Airr_8DCR4W.DerandSunflowerSharp.biased_krawtchouk_pascal_gap (a b n : Nat) :
    ∀ k : Nat,
      (a + b) * biasedSum a b n k =
      b * biasedSum a b (n + 1) k + binom n k * a ^ (k + 1) := by sorry
