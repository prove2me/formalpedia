-- Prove2me | Theorems.hex_33.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBM_psi_cont
-- name    : Formalism.FourierDecayAlt.P.PBM.psi_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:49:38.005038+00:00
-- url     : https://prove2.me/theorems/33b7f9f0-487c-5227-9270-dc5d30142131
-- title:
--   PBM: psi cont
-- statement:
--   The PBM construction uses the psi cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChiLIntegrable.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChiLIntegrable.lean#L62-L69

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Theorems.hex_64.hex_c5.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_psi_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.psi_cont (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) : Continuous fun g : B.Mat k r => psi k r z c g := by sorry
