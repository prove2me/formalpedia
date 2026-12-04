-- Prove2me | Theorems.hex_48.hex_22.Thm_MinDegST_Greedy_mainPart_spec
-- name    : MinDegST.Greedy.mainPart_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T11:02:37.488776+00:00
-- url     : https://prove2.me/theorems/4822f450-5e4f-5954-a17a-8dd4d46db081
-- title:
--   Specification of the greedy independent set program on a relocated input
-- statement:
--   Assume `Good n A V B σ0`. Let the state `σ` have register $0$ equal to the input length `L n A`, register $1$ equal to $B$, a copy of `σ0` at addresses $B+p$ for $p \le$ `L n A`, and zeros at every address from `H n A B` on. Then `mainPart` terminates within $15n + $ `wb n A 0` $ + 19$ steps. Afterwards register $1$ holds $H + 4n$, that address holds the length of `greedy A (ordUp n A n)`, and the following addresses hold the entries of this list in order.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 17.5

import Mathlib.Logic.Function.Basic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_74.hex_d9.Def_MinDegST_GreedyProgram

namespace MinDegST.Greedy

open MinDegST.RAM

theorem mainPart_spec (n : ℕ) (A : ℕ → List ℕ) (V B : ℕ) (σ0 : Regs) (g : Good n A V B σ0) (σ : Regs)
    (h0 : σ 0 = (L n A : ℤ)) (h1 : σ 1 = (B : ℤ))
    (hinp : ∀ p ≤ L n A, σ (B + p) = σ0 p) (hz : ∀ a, H n A B ≤ a → σ a = 0) :
    Runs V mainPart σ (fun k σ' => k ≤ 15 * n + wb n A 0 + 19 ∧
      σ' 1 = ((H n A B + 4 * n : ℕ) : ℤ) ∧
      σ' (H n A B + 4 * n) = ((greedy A (ordUp n A n)).length : ℤ) ∧
      (∀ i (hi : i < (greedy A (ordUp n A n)).length),
        σ' (H n A B + 4 * n + 1 + i) = (((greedy A (ordUp n A n))[i] : ℕ) : ℤ))) := by sorry

end MinDegST.Greedy
