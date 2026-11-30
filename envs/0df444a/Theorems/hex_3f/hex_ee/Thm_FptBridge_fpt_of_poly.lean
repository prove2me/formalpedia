-- Prove2me | Theorems.hex_3f.hex_ee.Thm_FptBridge_fpt_of_poly
-- name    : FptBridge.fpt_of_poly
-- status  : Proved
-- author  : @shosonoda
-- created : 2026-11-27T13:55:32.551362+00:00
-- url     : https://prove2.me/theorems/3fee694c-ba44-4229-a676-b2597aed69c9
-- title:
--   A polynomial-time word function on inputs padded by $2^{\kappa}$ symbols gives one machine with step bound $C\cdot 2^{C\kappa}(|x|+1)^{C}$
-- statement:
--   **Setting.** `Automatic.Poly` is the polynomial-time calculus of the Boolean-stack runtime in `Definitions.Def_QuantumMaxCutFiniteNumericRuntime`: `Automatic.Poly g` says that some `PolyProgram` (a finite multi-stack machine with Boolean stacks, together with a polynomial) computes $g$ on the canonical codes `enc` of its arguments, halting on every argument within the polynomial evaluated at the length of the code of the argument. `HMBinPacking.OutputsWithin M x y t` says that the multi-stack Turing machine `M` (Mathlib's `Turing.TM2ComputableAux Bool Bool`), started on the word $x$, halts with exactly the word $y$ on its output stack after at most $t$ steps.
--
--   **Statement.** Let the instances $a$ of a problem be encoded as Boolean words $\mathrm{ea}(a)$, and let $\kappa(a)\in\mathbb N$ be a parameter of the instances. Assume:
--
--   1. the parameter can be read off the input word in polynomial time: `kf` is an `Automatic.Poly` function from words to numbers with $\mathrm{kf}(\mathrm{ea}(a))=\kappa(a)$ for every $a$;
--   2. `f` is an `Automatic.Poly` function on pairs (word, list of units), so it runs in time polynomial in the length of the word plus the length of the list, on every such pair;
--   3. for every instance $a$, $f\bigl(\mathrm{ea}(a),\,u^{2^{\kappa(a)}}\bigr)=\mathrm{out}(a)$, where $u^{m}$ is the list of $m$ units.
--
--   Then there are a constant $C$ and one machine $M$, the same for all instances, such that for every instance $a$ the machine started on the plain word $\mathrm{ea}(a)$ halts with the plain word $\mathrm{out}(a)$ within $C\cdot 2^{C\kappa(a)}\cdot(|\mathrm{ea}(a)|+1)^{C}$ steps.
--
--   **Use.** A statement of the form "some machine solves the problem within an FPT step bound" reduces to exhibiting a polynomial-time function that may use a unary list of length $2^{\kappa}$ as fuel for its loops; no machine is built by hand.
--
--   **Remarks.** The values of $f$ matter only at the padding of length exactly $2^{\kappa(a)}$, and the values of `kf` only on the words $\mathrm{ea}(a)$; both must nevertheless be polynomial-time on all their arguments. The step bound is in the length of the input word; a bound in another size measure follows when the length of the word is bounded in the same form. Only bounds of the shape $2^{O(\kappa)}\cdot|x|^{O(1)}$ are covered; another dependence on a parameter $k$ is obtained by taking for $\kappa$ a function of $k$. The data $\mathrm{ea}$, $\kappa$, $\mathrm{out}$ only index the instances: the statement is equivalent to its case where instances are words and $\mathrm{ea}$ is the identity.
-- source:
--   Infrastructure lemma, not taken from a paper. It is stated on the Boolean-stack runtime `Definitions.Def_QuantumMaxCutFiniteNumericRuntime` and was first used in the accepted proofs of `SingleExpBisect.Main.lemma_3_11`, `lemma_5_1`, `theorem_1_1` and `theorem_1_2` (S. Kumabe, arXiv:2611.05982, machine statements).

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin

namespace FptBridge

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

/-- **From a polynomial-time function on padded inputs to a machine with an FPT step bound.**
If the parameter `κ` can be read off the input word in polynomial time (`kf`), and `f` is
polynomial-time on pairs (word, unary list) and maps the input word with a padding of exactly
`2 ^ κ` units to the required output, then one multi-stack Turing machine, started on the input
word alone, writes the output within `C * 2 ^ (C * κ) * (|input| + 1) ^ C` steps. -/
theorem fpt_of_poly {α : Type} (ea : α → List Bool) (κ : α → ℕ) (out : α → List Bool)
    (kf : List Bool → ℕ) (hk : Automatic.Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (f : List Bool × List Unit → List Bool) (hf : Automatic.Poly f)
    (hfa : ∀ a, f (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ a,
      HMBinPacking.OutputsWithin M (ea a) (out a)
        (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by sorry

end FptBridge
