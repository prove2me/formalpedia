-- Prove2me | Theorems.hex_14.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_zero_left
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_zero_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:48.596431+00:00
-- url     : https://prove2.me/theorems/14c57182-fda1-58ca-a252-7e7d5aa9487f
-- title:
--   Sym: herm zero left
-- statement:
--   The Sym construction uses the herm zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L91-L92

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Theorems.hex_d3.hex_1e.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_zero_left
import Theorems.hex_00.hex_ba.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_zero_left
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_7a.hex_b5.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_zero_left (y : Fin (2 * r + k + 1) → ℂ) : herm (Hpk k r) 0 y = 0 := by sorry
