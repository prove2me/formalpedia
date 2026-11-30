-- Prove2me | Theorems.hex_23.hex_38.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_mul__77b2b8ae907f
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_mul__77b2b8ae907f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:58:28.425046+00:00
-- url     : https://prove2.me/theorems/2338ef84-0b89-4b71-887c-af9b7e451de6
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst mul  77b2b8ae907f: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst mul  77b2b8ae907f
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst mul  77b2b8ae907f construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC LNab fst mul  77b2b8ae907f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L130-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LocalNablaHolds.lean#L130-L130

import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
import Definitions.hex_67.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalNablaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_mul__77b2b8ae907f (a b : Q.Pr V) : (a * b).1 = a.1 * b.1 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«LNab».«fst_mul'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_fst_mul__77b2b8ae907f
