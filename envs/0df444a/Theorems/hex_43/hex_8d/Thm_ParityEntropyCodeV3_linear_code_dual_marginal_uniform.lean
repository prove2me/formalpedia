-- Prove2me | Theorems.hex_43.hex_8d.Thm_ParityEntropyCodeV3_linear_code_dual_marginal_uniform
-- name    : ParityEntropyCodeV3.linear_code_dual_marginal_uniform
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:54:40.790598+00:00
-- url     : https://prove2.me/theorems/438de788-a7a6-50ae-ac0a-2080cedaf744
-- title:
--   Linear code dual marginal uniform: (3.1) General linear-code (d^perp - 1)-marginal uniformity:
-- statement:
--   (3.1) General linear-code (d^perp - 1)-marginal uniformity:
--       For ANY linear code C with nonzero dual codewords in `duals`, if S is nonempty
--       and S is not in `duals` (in particular whenever 0 < |S| < d^perp), then
--       sum_{x < 2^n} (q + p * sum_{c in duals} chi_c(x)) * chi_S(x) = 0!
--       This proves M_{d^perp - 1}(mu_{C, t}) = M_{d^perp - 1}(u) directly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.linear_code_dual_marginal_uniform` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L647-L696

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.linear_code_dual_marginal_uniform (n S : Nat) (q p : Int) (duals : List Nat)
    (hS : S < 2 ^ n) (hSne0 : S ≠ 0)
    (hduals_lt : ∀ c ∈ duals, c < 2 ^ n)
    (hS_notin : ∀ c ∈ duals, S ≠ c) :
    sumRange (2 ^ n) (fun x => (q + p * dualCodeSum n duals x) * walsh n S x) = 0 := by sorry
