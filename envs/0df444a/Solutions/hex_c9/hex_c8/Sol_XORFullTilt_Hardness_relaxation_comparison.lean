-- Prove2me | solution 1 for XORFullTilt.Hardness.relaxation_comparison
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T17:36:34.347393+00:00
-- url     : https://prove2.me/submissions/dc099da8-2931-43cf-baa3-651f51cfdf32
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame
import Theorems.hex_a1.hex_9a.Thm_XORFullTiltAux_classical_xor_relaxation
import Theorems.hex_75.hex_fe.Thm_XORFullTiltAux_quantum_xor_relaxation

set_option autoImplicit false
open Matrix Kronecker
open XORFullTilt.Hardness

/-- Lemma 3.3 reduces to its two literal conjuncts: the classical half is proved
directly, the quantum half remains an Open child. -/
theorem solution {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (G : TiltedGame X Y) :
    classicalValue (xorRelaxation G).game = classicalValue G.game ∧
    quantumValue (xorRelaxation G).game ≥ quantumValue G.game := by
  exact ⟨XORFullTiltAux.classical_xor_relaxation G,
         XORFullTiltAux.quantum_xor_relaxation G⟩
