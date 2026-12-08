-- Prove2me | Theorems.hex_37.hex_dc.Thm_FaginSpectra_theorem_25
-- name    : FaginSpectra.theorem_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:30.620037+00:00
-- url     : https://prove2.me/theorems/37dc61d6-f6fd-5ec7-ac5e-37ea1bb54bc9
-- title:
--   Theorem 25: $\mathrm{NP}_1=\mathrm P_1$ iff one-tape NTM time $T\ge2^l$ is one-tape DTM time $T^k$
-- statement:
--   $\mathrm{NP}_1=\mathrm P_1$ iff there is a constant $k$ such that for every countable function $T$ with $T(l)\ge2^l$ for each $l$ and every language $A$ recognized by a nondeterministic one-tape Turing machine in time $T$, $A$ is recognized by a deterministic one-tape Turing machine in time $l\mapsto T(l)^k$.
--
--   Differences from the source:
--   - reading: T countable: a positive integer c and a two-tape deterministic machine that operates in time cT which, for each l and each word of length l as input, halts with a string of at least T(l) tallies on its second tape (p. 52) → CountableFn T: a two-tape deterministic NTM Bool, a tally symbol and c > 0 such that on every input word over {0,1} of length l the machine halts (q_A or q_R) within c·T(l) steps with at least T(l) occurrences of the tally symbol on tape 2; reason: the input alphabet is not given and only the input length matters; 'operates in time cT' constrains accepted words only, which is void for a machine halting in q_R, so it is read as a bound on the halting time
--   - encoding: Section 3 machine ⟨K, Γ, B, Σ, δ, q₀, q_A, q_R⟩ with Σ ⊆ Γ − {B}, δ defined on (K − {q_A, q_R}) × Γ^m, head positions 1 ≤ i_j ≤ len(α^j) + 1 (pp. 49-50) → structure NTM α: input alphabet a type α mapped injectively into Γ ∖ {B}; δ a total function on K × Γ^m whose values at q_A, q_R are never used (a step requires q ≠ q_A, q_R); 0-based head positions; tape ⟨0, _⟩ is tape 1; reason: Lean convention; the same machines, moves and computations
--   - encoding: languages over finite sets of symbols Σ; a class equality or closure property over all such languages → (α : Type) [Finite α], words List α, complements Aᶜ in List α; reason: Lean convention
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Theorem 25, p. 68 (PDF 27)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_f2.hex_4c.Def_FaginSpectra_Countable

set_option autoImplicit false

namespace FaginSpectra

/-- Theorem 25 (p. 68, PDF 27). `NP₁ = P₁` iff there is a constant `k` such that, for every
countable `T` with `T(l) ≥ 2ˡ` for each `l` and every language `A` recognized by a
nondeterministic one-tape Turing machine in time `T`, `A` is recognized by a deterministic
one-tape Turing machine in time `Tᵏ`. -/
theorem theorem_25 :
    NP1eqP1 ↔ ∃ k : ℕ, ∀ T : ℕ → ℕ, CountableFn T → (∀ l, 2 ^ l ≤ T l) →
      ∀ (α : Type) [Finite α] (A : Set (List α)), NRecTime1 A T →
        DRecTime1 A (fun l => T l ^ k) := by sorry

end FaginSpectra
