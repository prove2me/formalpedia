-- Prove2me | Theorems.hex_2a.hex_8a.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_nk_pos_of_det
-- name    : Formalism.FourierDecayAlt.P.PBI.Sm.nk_pos_of_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:36:50.049065+00:00
-- url     : https://prove2.me/theorems/2a8a9514-134c-58c0-8905-59c278abbe98
-- title:
--   Sm: nk pos of det
-- statement:
--   The Sm construction uses the nk pos of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffAtSecondCoordinate.lean#L106-L122

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF Formalism.FourierDecayAlt.P.PBI
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {r : ℕ} (T T' : ℝ)

theorem Formalism.FourierDecayAlt.P.PBI.Sm.nk_pos_of_det {M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hdet : M.det ≠ 0) : 0 < nk M := by sorry
