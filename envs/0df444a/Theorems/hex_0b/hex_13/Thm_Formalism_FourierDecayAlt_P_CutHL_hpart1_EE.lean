-- Prove2me | Theorems.hex_0b.hex_13.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart1_EE
-- name    : Formalism.FourierDecayAlt.P.CutHL.hpart1_EE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:16.636313+00:00
-- url     : https://prove2.me/theorems/0b131839-340b-54e7-a652-559ef4c30f75
-- title:
--   Cut HL: hpart1 EE
-- statement:
--   The Cut HL construction uses the hpart1 EE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L196-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLTorus.lean#L196-L203

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.CutHL.hpart1_EE (hj : j + 1 ≤ r) :
    hpart1 (Hpk k r) (Matrix.single (eI k r ⟨j, by omega⟩) (eI k r ⟨j, by omega⟩) (1 : ℂ)) =
      hM k r j hj (Fin.last j) (Fin.last j) (1 / 2) := by sorry
