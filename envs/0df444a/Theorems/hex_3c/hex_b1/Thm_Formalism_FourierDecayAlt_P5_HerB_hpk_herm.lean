-- Prove2me | Theorems.hex_3c.hex_b1.Thm_Formalism_FourierDecayAlt_P5_HerB_hpk_herm
-- name    : Formalism.FourierDecayAlt.P5.HerB.hpk_herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:03:08.350339+00:00
-- url     : https://prove2.me/theorems/3cb12f45-13ff-5be1-8ac1-fb26e670210a
-- title:
--   Her B: hpk herm
-- statement:
--   The Her B construction uses the hpk herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactZetaLe.lean#L64-L70

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_83.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_herm
import Theorems.hex_f0.hex_77.Thm_Formalism_FourierDecayAlt_P_Ux10_hpk_herm
import Theorems.hex_7d.hex_eb.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_herm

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
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P5.HerB.hpk_herm (k r : ℕ) : (Hpk k r)ᴴ = Hpk k r := by sorry
