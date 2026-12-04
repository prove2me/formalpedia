-- Prove2me | Theorems.hex_11.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRCentre_rdV_zero__f3ee2a6507ad
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRCentre_rdV_zero__f3ee2a6507ad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:43.296119+00:00
-- url     : https://prove2.me/theorems/110974c1-492d-5e8f-a1a9-7fa010e0c489
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC RRCentre rd V zero  f3ee2a6507ad: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC RRCentre rd V zero  f3ee2a6507ad
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC RRCentre rd V zero  f3ee2a6507ad construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC RRCentre rd V zero  f3ee2a6507ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRCentre.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRCentre.lean#L173-L176

import Definitions.hex_55.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRotCut
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_1e.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRRCentre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRCentre_rdV_zero__f3ee2a6507ad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : Q.Mx k r → E) (g : Q.Mx k r) :
    RdV (0 : Q.Mx k r) f g = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«RRCentre».«rdV_zero'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRCentre_rdV_zero__f3ee2a6507ad
