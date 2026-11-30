-- Prove2me | Theorems.hex_10.hex_f7.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_entOK_fnP
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_fnP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:18:39.209805+00:00
-- url     : https://prove2.me/theorems/10f70ed7-451d-451a-96f8-9c78774b0a49
-- title:
--   GC: ent OK fn P
-- statement:
--   The GC construction uses the ent OK fn P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCModelLocal.lean#L166-L167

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.entOK_fnP (f fb : (MA.DQ P).R) : EntOK P (MA.sc P (MA.DQ P) ((MA.DQ P).fnP f fb)) := by sorry
