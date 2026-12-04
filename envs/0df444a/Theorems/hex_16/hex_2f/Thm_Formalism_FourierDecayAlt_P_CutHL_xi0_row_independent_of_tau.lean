-- Prove2me | Theorems.hex_16.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutHL_xi0_row_independent_of_tau
-- name    : Formalism.FourierDecayAlt.P.CutHL.xi0_row_independent_of_tau
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:42:27.886587+00:00
-- url     : https://prove2.me/theorems/162fee00-f4a9-57e2-8e03-74de99db6107
-- title:
--   Cut HL: xi0 row independent of tau
-- statement:
--   The Cut HL construction uses the xi0 row independent of tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLFrozen.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutHLFrozen.lean#L189-L192

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.CutHL.xi0_row_independent_of_tau (hj : j + 1 ≤ r) (Z : Matrix (Fin j) (Fin j) ℂ) (τ τ' : ℂ) (γ : B.Mat k (r - (j + 1)))
    (a : Fin r) (ha : a.val < j) : PBG.xi0 (x0 k r j hj Z τ' γ) a = PBG.xi0 (x0 k r j hj Z τ γ) a := by sorry
