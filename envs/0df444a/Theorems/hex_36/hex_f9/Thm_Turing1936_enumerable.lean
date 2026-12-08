-- Prove2me | Theorems.hex_36.hex_f9.Thm_Turing1936_enumerable
-- name    : Turing1936.enumerable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:53.114494+00:00
-- url     : https://prove2.me/theorems/36f96aff-4647-5653-98a3-8e8cc915947e
-- title:
--   Enumerability (§5) — the computable sequences and numbers are enumerable via description numbers
-- statement:
--   Every computable sequence $s$ has a satisfactory number $n$ such that the machine with D.N $n$ computes $s$; two machines with the same D.N do not compute different sequences; hence the set of computable sequences and the set of computable numbers are countable (enumerable).
--
--   Differences from the source:
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
--   - encoding: 'enumerable' → Set.Countable; reason: enumerable in the paper's sense = finite or countably infinite
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, Enumerability of the computable sequences and numbers (§5), p. 241

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# Turing (1936/37): `Turing1936.enumerable`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Enumerability of the computable sequences and numbers (§5, p. 241): every computable sequence
is computed by every machine `M(n)` with a suitable satisfactory `n`; no description number
determines more than one computed sequence; hence the computable sequences and the computable
numbers are enumerable (countable). -/
theorem enumerable :
    (∀ s : ℕ → Bool, ComputableSeq s →
        ∃ n : ℕ, Satisfactory n ∧ ∀ M : Machine, M.dn = n → M.Computes s) ∧
    (∀ (M M' : Machine) (s s' : ℕ → Bool), M.dn = M'.dn → M.Computes s → M'.Computes s' →
        s = s') ∧
    {s : ℕ → Bool | ComputableSeq s}.Countable ∧
    {x : ℝ | ComputableNumber x}.Countable := by sorry

end Turing1936
