-- Prove2me | Theorems.hex_47.hex_14.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_algebraMap
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:06:07.351066+00:00
-- url     : https://prove2.me/theorems/47147f18-8bf9-5aa0-9ec9-ac0d944f99f7
-- title:
--   GC: ent OK algebra Map
-- statement:
--   The GC construction uses the ent OK algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L139-L147

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_d1.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCModelLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_algebraMap (z : ℂ) : EntOK P (algebraMap ℂ (MA.A P (MA.DQ P)) z) := by sorry
