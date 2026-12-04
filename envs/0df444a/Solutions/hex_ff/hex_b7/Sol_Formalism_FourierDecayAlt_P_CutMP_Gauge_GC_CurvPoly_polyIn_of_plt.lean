-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly.polyIn_of_plt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:01.68247+00:00
-- url     : https://prove2.me/submissions/4409e3bc-5418-4d17-b2ef-971384180934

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
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
theorem _root_.solution {f : ℂ → R} {d : ℕ} (h : PLT (d + 1) f) : MAx3.G.PolyIn f d := h
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.CurvPoly
