-- Prove2me | Theorems.hex_1d.hex_22.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_actA_one
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.actA_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:40:47.075308+00:00
-- url     : https://prove2.me/theorems/1d226a0b-fca8-551e-8c2f-2a418f90308e
-- title:
--   GC: act A one
-- statement:
--   The GC construction uses the act A one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCGenToQQ.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCGenToQQ.lean#L87-L91

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_b2.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntertwinerStructure
import Definitions.hex_1b.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCGenToQQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
  {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.actA_one (f : M.Ty P → MA.SmQ P.r P.TT) : MA.actA P 1 f = f := by sorry
