-- Prove2me | Theorems.hex_23.hex_a8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSReal_integ_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.integ_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:48.255337+00:00
-- url     : https://prove2.me/theorems/23a8d230-75d3-5bd5-a3b7-1afbb90a244c
-- title:
--   SSReal: integ of
-- statement:
--   The SSReal construction uses the integ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnReal.lean#L245-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnReal.lean#L245-L250

import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
import Definitions.hex_7e.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSConst
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_cf.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSReal.integ_of (P : M.Par) (f S : ℂ → ℂ) (hf : ContinuousOn f (Ann P)) (hS : HasCompactSupport S)
    (hSs : tsupport S ⊆ Ann P) (hfS : ∀ ζ, S ζ = 0 → f ζ = 0) : Integrable f := by sorry
