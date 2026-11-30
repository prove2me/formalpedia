-- Prove2me | Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_smul_left
-- name    : Formalism.FourierDecayAlt.P5.HerB.hb_smul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:06:27.203046+00:00
-- url     : https://prove2.me/theorems/013316f3-bdc6-49bd-b081-7dc2e3016fb3
-- title:
--   Her B: hb smul left
-- statement:
--   The Her B construction uses the hb smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L25-L26

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)

theorem Formalism.FourierDecayAlt.P5.HerB.hb_smul_left (c : ℂ) (x w : Fin m → ℂ) : herm H (c • x) w = c * herm H x w := by sorry
