-- Prove2me | Theorems.hex_20.hex_7f.Thm_Turing1936_computable_definable
-- name    : Turing1936.computable_definable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:12.082279+00:00
-- url     : https://prove2.me/theorems/207f59d9-a770-550e-9095-28718b933f16
-- title:
--   Computable sequences are definable by axioms (§9 II) (corrected: repaired notion of 'defines') — every computable sequence is defined by some axiom
-- statement:
--   For every computable sequence $\alpha$ there is a formula $\mathfrak B$ such that the axiom $P\ \&\ \mathfrak B$ defines $\alpha$ in the sense of §9 II (with the correction of `DefinesSeq`).
--
--   Differences from the source:
--   - correction: '𝔄 defines α': −𝔄 not provable and, for each n, one of (Aₙ), (Bₙ) provable → DefinesSeq: (Aₙ) provable iff the n-th figure is 1 and (Bₙ) provable iff it is 0; reason: the repaired notion (see defined_computable, counterexample 𝔄 = P & −F(u,u′) & G_α(u)) implies the printed one, so this conclusion implies the paper's
--   - reading: 'the numbers α definable in this way by the use of axioms include all the computable numbers' → stated for sequences: every computable sequence is defined by an axiom; reason: in §9 II α is a sequence; a number is computable iff some sequence for it is
--   - reading: 'the terms of 𝔄 must include … P' → the axiom is P & 𝔅; reason: P is a conjunct of the axiom
--   - reading: provable in the restricted functional calculus 𝔎 (Hilbert–Ackermann 1931, ch. 3) → Provable: tautology instances, H–A axioms (e) (x)A→A(y) and (f) A(y)→(∃x)A, modus ponens, rules (γ); formulas over predicate variables of every arity, no equality or function symbols, free variables allowed; reason: same provable formulae as H–A's calculus (both are complete for first-order logic without equality); H–A's substitution rules are admissible for the schematic axioms
--   - reading: a-machine of §§1–2 (tape, scanned square, table; 'prints') → table in standard form (N1)–(N3) as a list of lines qᵢSⱼSₖXqₘ (at most one per (qᵢ,Sⱼ)), tape squares indexed by ℕ, start on square 0 in q₁, a missing line or a left move on square 0 is no possible move, a line prints Sₖ only when Sₖ ≠ Sⱼ; reason: §5 puts every table in this form and writes 'no printing' as PSⱼ; §11 numbers the squares u, u′, u″, … from the start square; the paper never fixes the tape's left end
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, Every computable sequence is definable by an axiom (§9 II), p. 253

import Mathlib
import Definitions.hex_47.hex_d7.Def_Turing1936_Defines

/-!
# Turing (1936/37): `Turing1936.computable_definable`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Every computable sequence is definable by an axiom (§9 II, p. 253): for every computable
sequence `α` there is a formula `𝔅` such that the axiom `P & 𝔅` (which has the Peano part `P`
among its terms) defines `α`. -/
theorem computable_definable (α : ℕ → Bool) (h : ComputableSeq α) :
    ∃ B : Formula, DefinesSeq (Formula.conj axP B) α := by sorry

end Turing1936
