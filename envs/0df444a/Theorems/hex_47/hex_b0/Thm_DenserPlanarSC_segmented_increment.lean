-- Prove2me | Theorems.hex_47.hex_b0.Thm_DenserPlanarSC_segmented_increment
-- name    : DenserPlanarSC.segmented_increment
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-16T05:57:36.250529+00:00
-- url     : https://prove2.me/theorems/47b0d6db-ec9a-5d56-8931-5a50bb0824a7
-- title:
--   Segmented increment with three clean wires and an affine Toffoli budget
-- statement:
--   Fix an $n$-bit classical mask $m$ and a classical initial flag $r_0\in\{0,1\}$. On little-endian data $x$, define the segmented increment $F_{m,r_0}(x)=z$ by the following recurrence for $0\le i<n$.
--   $$
--   z_i=x_i\oplus(m_i\land r_i),\qquad
--   r_{i+1}=\begin{cases}
--   x_i\land r_i & m_i=1,\\
--   x_i\lor r_i & m_i=0.
--   \end{cases}
--   $$
--   The final flag is discarded from the specification. An unselected position is unchanged and its input bit can restart the increment. The controlled version maps $(x,b)$ to $(F_{m,r_0}(x),b)$ when the final control bit $b=1$ and fixes the input when $b=0$.
--
--   Prove that there are absolute real constants $K,L$ such that for every width, mask and initial flag both maps have circuits correct on all inputs with three clean wires, no dirty wires and Toffoli count at most
--   $$2n+L\sum_{i=0}^{n-1}(2m_i-1)+K.$$
--   Clean wires begin and end at zero. Gates are NOT, CNOT, Toffoli and AND uncomputation with its exact precondition. Only Toffolis count.
--
--   This is a proposed sufficient resource bound for the two complementary passes in constant addition. The coefficients allow selected and unselected positions to incur different costs.
-- source:
--   Derived auxiliary question for Low et al., arXiv:2605.30455v1, Lemma 8. Segmentation inspired by arXiv:2612.03014, Sec. 1. The affine budget is a new sufficient condition.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

theorem segmented_increment :
    ∃ (K L : ℝ) (F : ∀ n : ℕ, (Fin n → Bool) → Bool → (Fin n → Bool) → Fin n → Bool),
    (∀ (n : ℕ) (m x : Fin (n+1) → Bool) (r : Bool),
      F (n+1) m r x = Fin.cons (x 0 ^^ (m 0 && r))
        (F n (Fin.tail m) (if m 0 then x 0 && r else x 0 || r) (Fin.tail x))) ∧
    ∀ (n : ℕ) (m : Fin n → Bool) (r : Bool),
      let B := 2 * (n : ℝ) + L * (∑ i, if m i then (1 : ℝ) else -1) + K
      Realizable n 3 0 (fun _ => True) (F n m r) (fun t => (t : ℝ) ≤ B) ∧
      Realizable (n+1) 3 0 (fun _ => True)
        (fun v => Fin.snoc (α := fun _ => Bool)
          (if v (Fin.last n) then F n m r (Fin.init v) else Fin.init v) (v (Fin.last n)))
        (fun t => (t : ℝ) ≤ B) := by sorry

end DenserPlanarSC
