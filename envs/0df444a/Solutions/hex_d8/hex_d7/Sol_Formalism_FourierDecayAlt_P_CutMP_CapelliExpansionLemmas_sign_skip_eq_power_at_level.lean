-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.sign_skip_eq_power_at_level
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:16:55.852978+00:00
-- url     : https://prove2.me/submissions/16d385f1-2416-4851-bd75-9ba2a6d80a4c

import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.Q
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
theorem _root_.solution (L : Fin (r + 1)) (s : Fin (mdim k r L)) (w : Fin (mdim k r L - 1)) :
    sg2 s (skip1 s w) = (-1) ^ ((s : ℕ) + (w : ℕ))  := by
  unfold Formalism.FourierDecayAlt.Q.sg2 Formalism.FourierDecayAlt.Q.skip1
  by_cases h : w.val < s.val
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]
    refine (if_neg (show ¬ w.val + 1 < s.val by omega)).trans ?_
    show (-1 : ℤ) ^ (s.val + (w.val + 1) + 1) = (-1) ^ (s.val + w.val)
    rw [show s.val + (w.val + 1) + 1 = s.val + w.val + 2 by ring, pow_add, neg_one_sq, mul_one]

