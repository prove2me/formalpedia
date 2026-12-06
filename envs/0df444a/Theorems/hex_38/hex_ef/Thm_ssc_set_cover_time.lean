-- Prove2me | Theorems.hex_38.hex_ef.Thm_ssc_set_cover_time
-- name    : ssc_set_cover_time
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:39.105642+00:00
-- url     : https://prove2.me/theorems/38efcf9c-4913-5e46-89a2-ec989b1d4a2c
-- title:
--   Uniform subexponential time and polynomial space for minimum set cover
-- statement:
--   One fixed finite-state deterministic Turing machine outputs the minimum cover size, or infinity if no cover exists, for any family of distinct sets of size at most $k$. It uses polynomial space in the serialized input length. For all sufficiently large $n$ and $\varepsilon=k/\sqrt{\log_2 n}\leq 1/3$, it takes at most $2^{C\varepsilon\log_2(1/\varepsilon)n}$ actual transitions, with one constant $C$ independent of $k,n,m$.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Theorem 1.1, p. 2

import Definitions.hex_28.hex_9f.Def_SscInputs

theorem ssc_set_cover_time :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c p n₀ : ℕ), 0 < c ∧ 2 ≤ n₀ ∧
      ∀ (n m k : ℕ) (sets : Fin m → Finset (Fin n)),
        0 < k → Function.Injective sets → (∀ i, (sets i).card ≤ k) →
        ∃ t : ℕ, Ssc.HaltsUsing M (Ssc.encodeCover k sets) (Ssc.coverAnswer sets)
          t (((Ssc.encodeCover k sets).length + 2) ^ p) ∧
          (n₀ ≤ n → Ssc.epsilon k n ≤ 1 / 3 →
            (t : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * Ssc.coverExponent k n)) := by sorry
