-- Prove2me | Theorems.hex_2c.hex_a1.Thm_MultidimBFM_lemma_5_1
-- name    : MultidimBFM.lemma_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:07.245912+00:00
-- url     : https://prove2.me/theorems/2ca113e7-2434-5abc-94b3-729aefc1054a
-- title:
--   Lemma 5.1 — Mechanism 2ndOpt is well defined: some S′ ∈ S_{i′} has c_{i′}(S′) ≤ B
-- statement:
--   In Mechanism 2ndOpt, for every profile $c\in C$ there exist a player $i'$ and a set $S'\in S_{i'}$ with $c_{i'}(S')\le B$.
--
--   Differences from the source:
--   - encoding: finite item set U, players N = [k], partition {G_i} of U → items Fin n, players Fin k with 0 < k, partition given by owner : Fin n → Fin k (G_i = owner⁻¹(i), possibly empty); reason: Lean convention; every partition of U among k players is an owner map, and a player owning no item is inert
--   - encoding: private cost c_i : 2^{G_i} → ℝ₊, monotone and normalized, from a public class C_i → c_i : Finset (Fin n) → ℝ with c_i(S) = c_i(S ∩ G_i), c_i(∅) = 0, monotone (IsCostFn / IsCostClass); reason: bijection with the paper’s cost functions on 2^{G_i}; nonnegativity follows from normalization and monotonicity
--   - encoding: budget B → 0 ≤ B; reason: nondegeneracy: for B < 0 no set is affordable and the maxima defining opt_i / OPT_Alg range over an empty family
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, Lemma 5.1, p. 24, PDF 25

import Mathlib
import Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt

namespace MultidimBFM

/-- **Lemma 5.1** (Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design,
arXiv:2508.09367v3, Lemma 5.1, p. 24, PDF 25). In Mechanism 2ndOpt there exist some player `i'`
and some `S' ∈ S_{i'}` such that `c_{i'}(S') ≤ B`.

**Formalization Note.** `k ≥ 1` (a player exists) and `B ≥ 0` (every `opt_i` is a maximum over a
nonempty family) are the setting's nondegeneracy. -/
theorem lemma_5_1 {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (hC : IsCostClass owner C) (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (B : ℝ)
    (hB : 0 ≤ B) (c : Profile n k) (hc : InClass C c) :
    ∃ i S, InSecondOptFamily owner v B c i S ∧ c i S ≤ B := by sorry

end MultidimBFM
