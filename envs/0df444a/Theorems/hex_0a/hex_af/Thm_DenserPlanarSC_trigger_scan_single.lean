-- Prove2me | Theorems.hex_0a.hex_af.Thm_DenserPlanarSC_trigger_scan_single
-- name    : DenserPlanarSC.trigger_scan_single
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T07:23:20.76914+00:00
-- url     : https://prove2.me/theorems/0aafd743-32e2-5e18-9d1f-52dc6f2a0194
-- title:
--   Data-triggered segmented increment at one selected position
-- statement:
--   Let $0\le j<n$. A segmented increment has a read-only enable $b$, a trigger $t$, and data $x_0,\dots,x_{n-1}$. Suppose that only position $j$ is selected. Prove that a circuit with three clean ancillae, no dirty ancillae and at most $2j+1$ Toffoli gates implements
--   $$x_j\longmapsto x_j\oplus\left(b\land\left(t\lor\bigvee_{i<j} x_i\right)\right)$$
--   while fixing all other inputs. No gate may target $b$. The physical data order is $b,t,x_0,\ldots,x_{n-1}$, and correctness is required on every input. Allowed gates are NOT, CNOT, Toffoli and exact AND uncomputation. Clean wires start and end at zero.
--
--   This gives a width-independent construction for all masks of Hamming weight one in the data-triggered scan problem.
-- source:
--   Single-selected-position subcase of DenserPlanarSC.trigger_scan for Low et al., arXiv:2605.30455v1, Lemma 8. Conditional workspace method related to Khattar and Gidney, arXiv:2407.17966, Fig. 3.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC
theorem trigger_scan_single (n : ℕ) (j : Fin n) :
    ∃ C : List (RGate (n+2+3+0)),
      (∀ g ∈ C, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ 0) ∧
      Computes (d := n+2) (a := 3) (e := 0) C (fun _ => True)
        (fun v => xorWire v j.succ.succ (v 0 && decide
          (∃ i : Fin (n+2), 1 ≤ i.val ∧ i.val ≤ j.val+1 ∧ v i = true))) ∧
      toffoliCount C ≤ 2*j.val + 1 := by sorry
end DenserPlanarSC
