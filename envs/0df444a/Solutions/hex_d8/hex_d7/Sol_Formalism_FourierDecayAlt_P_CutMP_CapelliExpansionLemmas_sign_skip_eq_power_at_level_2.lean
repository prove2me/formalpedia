-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas.sign_skip_eq_power_at_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:01:30.647546+00:00
-- url     : https://prove2.me/submissions/1d021fe8-89b1-40fb-9de7-5c4e99c1bd7e

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f9.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepABorder
import Definitions.hex_c8.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepALevel
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
theorem _root_.solution (L : Fin (r + 1)) (s : Fin (mdim k r L)) (w : Fin (mdim k r L - 1)) :
    sg2 s (skip1 s w) = (-1) ^ ((s : ℕ) + (w : ℕ)) := by
  unfold sg2 skip1
  by_cases hw : (w : ℕ) < s
  · simp [hw]
  · have h2 : ¬ ((w : ℕ) + 1 < s) := by omega
    simp only [hw, h2, ↓reduceIte, Fin.val_mk]
    ring
end Formalism.FourierDecayAlt.P.CutMP.CapelliExpansionLemmas
