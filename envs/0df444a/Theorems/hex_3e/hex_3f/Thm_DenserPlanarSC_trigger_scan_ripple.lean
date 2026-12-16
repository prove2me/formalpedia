-- Prove2me | Theorems.hex_3e.hex_3f.Thm_DenserPlanarSC_trigger_scan_ripple
-- name    : DenserPlanarSC.trigger_scan_ripple
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:10:22.45228+00:00
-- url     : https://prove2.me/theorems/3e3f3d1d-ac5b-5ebb-9c6a-167af596dd77
-- title:
--   Data-triggered segmented increment with one clean wire per flag
-- statement:
--   Consider the data-triggered segmented increment on a binary mask $m$ of length $n$. The data wires are the read-only enable $b$, the trigger $t$ and the word $x_0,\ldots,x_{n-1}$, in this order. Set $r_0=t$ and define
--   $$z_i=x_i\oplus(m_i\land r_i),\qquad
--   r_{i+1}=\begin{cases}x_i\land r_i & m_i=1,\\ x_i\lor r_i & m_i=0.\end{cases}$$
--   The circuit fixes $b,t$ and returns $z$ if enabled, or the input word otherwise. No gate may target $b$.
--
--   For every nonempty selection, let $j$ be its last selected zero-based position. Prove that this permutation can be realized on all inputs with exactly $j+1$ Toffolis, $j+1$ clean wires and no dirty wires. Clean wires must be restored. Allowed gates are NOT, CNOT, Toffoli and AND uncomputation with the exact AND precondition. Only Toffolis count.
--
--   This gives an upper bound with workspace growing up to the last selected position, to compare with the three-clean-wire question.
-- source:
--   Derived workspace variant of DenserPlanarSC.trigger_scan, related to the flag construction in Low et al., arXiv:2605.30455v1, Appendix E.1, Lemma 8.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC
theorem trigger_scan_ripple :
    ∃ F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool,
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n : ℕ) (m : Fin n → Bool) (j : Fin n), m j = true →
    (∀ i : Fin n, j < i → m i = false) →
    ∃ C : List (RGate (n+2+(j.val+1)+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := j.val+1) (e := 0) C (fun _ => True)
        (fun v => Fin.cons (v 0) (Fin.cons (Fin.tail v 0)
          (if v 0 then F n m (Fin.tail v 0) (Fin.tail (Fin.tail v))
           else Fin.tail (Fin.tail v)))) ∧
      toffoliCount C = j.val+1 := by sorry
end DenserPlanarSC
