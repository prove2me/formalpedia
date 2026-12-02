-- Prove2me | Theorems.hex_05.hex_50.Thm_Miyadera2026_symmetries
-- name    : Miyadera2026.symmetries
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:17:39.585928+00:00
-- url     : https://prove2.me/theorems/0550295e-d7af-5aec-9cae-d43c65a51f8a
-- title:
--   Lemma 2.3: symmetries
-- statement:
--   Complementing every answer maps $A_n$ to itself and negates the surplus; reversing the order maps $A_n$ to itself and keeps the surplus; hence $D^w_i(n)=D^w_{n-1-i}(n)$ for every weight $w$ and question $i$, and $W_i(n)=2\sum_{\varepsilon\in A_n,\,d(\varepsilon)>0}d(\varepsilon)\varepsilon_i$. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Lemma 2.3

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem symmetries (n : ℕ) :
    (∀ ε ∈ adm n, (fun j => !ε j) ∈ adm n ∧ surplus (fun j => !ε j) = -surplus ε) ∧
    (∀ ε ∈ adm n, (fun j => ε j.rev) ∈ adm n ∧ surplus (fun j => ε j.rev) = surplus ε) ∧
    (∀ (w : ℕ → ℝ) (i : Fin n), Dw w n i = Dw w n i.rev) ∧
    (∀ i : Fin n, 2 * ∑ ε ∈ keys n, surplus ε * sgn (ε i) = W n i) := by sorry

end Miyadera2026
