-- Prove2me | Theorems.hex_31.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_esI_inj
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.esI_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:42.988606+00:00
-- url     : https://prove2.me/theorems/312b6434-fb4c-5277-b365-bf3c2bd39f6c
-- title:
--   Rv B: es I inj
-- statement:
--   The Rv B construction uses the es I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L19-L20

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_8e.hex_7c.Thm_Formalism_FourierDecayAlt_P_Qx4_esI_inj
import Theorems.hex_6d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx7_esI_inj
import Theorems.hex_e0.hex_a8.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_esI_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.esI_inj {a b : Fin r} (h : esI k r a = esI k r b) : a = b := by sorry
