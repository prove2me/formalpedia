-- Prove2me | Theorems.hex_3d.hex_e2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_CurvPoly_GG_nabs
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.GG_nabs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:56.606865+00:00
-- url     : https://prove2.me/theorems/3de272e2-40df-5a0d-956e-1404f14c27cc
-- title:
--   Curv Poly: GG nabs
-- statement:
--   The Curv Poly construction uses the GG nabs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTCCurvPoly.lean#L158-L171

import Definitions.hex_e6.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPolyCut
import Definitions.hex_44.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCCurvPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.GG_nabs : d.L.GG * (d.L.nabs * (d.L.ζb * d.L.GGi)) =
    d.L.ζb * d.L.nabs + algebraMap ℂ A d.L.TT * d.L.GGi := by sorry
