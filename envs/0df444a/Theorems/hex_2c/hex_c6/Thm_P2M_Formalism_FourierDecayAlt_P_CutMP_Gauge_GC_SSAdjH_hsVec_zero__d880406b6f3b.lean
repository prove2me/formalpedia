-- Prove2me | Theorems.hex_2c.hex_c6.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_hsVec_zero__d880406b6f3b
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_hsVec_zero__d880406b6f3b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:26.195616+00:00
-- url     : https://prove2.me/theorems/2cc60a10-023e-5220-9c67-8fa724d0a8bd
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC SSAdj H hs Vec zero  d880406b6f3b: P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC SSAdj H hs Vec zero  d880406b6f3b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC SSAdj H hs Vec zero  d880406b6f3b construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge GC SSAdj H hs Vec zero  d880406b6f3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSAdjH.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSAdjH.lean#L20-L23

import Definitions.hex_21.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSCut
import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_9d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeA
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_8b.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSAdjH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSAdjH
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.NFx4
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_hsVec_zero__d880406b6f3b : B.hsVec (0 : Wq →L[ℂ] Wp) = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«GC».«SSAdjH».«hsVec_zero'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSAdjH_hsVec_zero__d880406b6f3b
