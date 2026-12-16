-- Prove2me | Theorems.hex_2b.hex_3c.Thm_DenserPlanarSC_odd_add_two_clean
-- name    : DenserPlanarSC.odd_add_two_clean
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T03:40:24.885+00:00
-- url     : https://prove2.me/theorems/2b3c2761-6707-567e-88e9-4154edf924b8
-- title:
--   Odd constant addition with two clean ancillae and borrowed wires
-- statement:
--   Let $n\ge 1$ and let $y$ be an odd classical integer with $1\le y<2^n$. On an $n$-bit little-endian register, $\mathrm{AddC}_n$ sends $x$ to $x+y$ modulo $2^n$. Its controlled version $\mathrm{CAddC}_n$ sends $(x,c)$ to $(x+cy\bmod 2^n,c)$ for a control bit $c$ on the last data wire.
--
--   Prove that there is an absolute real constant $K$, independent of $n,y$, such that for every such pair both maps admit reversible circuits correct on every input with the following resources, given as (clean wires, dirty wires, upper bound on Toffoli count).
--
--   $$\begin{aligned}&\mathrm{AddC}_n,\ \mathrm{CAddC}_n &&(2,\max(n-2,0),3n+K).\end{aligned}$$
--
--   Clean wires start and end at zero. Dirty wires must be restored for every initial assignment. Allowed gates are NOT, CNOT, Toffoli and measurement-based AND uncomputation with its exact AND precondition. Only Toffoli gates are counted. This is the odd-constant construction needed for the corresponding pair of resource bounds in Lemma 8.
-- source:
--   Derived subproblem of Low et al., A Denser Planar Surface Code, arXiv:2605.30455v1, Appendix E.1, Lemma 8, p. 88. Restricted to odd constants and upper bounds.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

theorem odd_add_two_clean :
    ∃ K : ℝ, ∀ n y : ℕ, 1 ≤ y → y < 2 ^ n → Odd y →
      Realizable n 2 (n - 2) (fun _ => True) (addConstMap n y)
        (fun t => (t : ℝ) ≤ 3 * n + K) ∧
      Realizable (n + 1) 2 (n - 2) (fun _ => True) (ctrlAddConstMap n y)
        (fun t => (t : ℝ) ≤ 3 * n + K) := by sorry

end DenserPlanarSC
