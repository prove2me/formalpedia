-- Prove2me | Theorems.hex_2c.hex_39.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_RRCentre_hasDerivAt_genW
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre.hasDerivAt_genW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:51.159214+00:00
-- url     : https://prove2.me/theorems/2c391c98-fbf7-5ee1-b92e-d05af5ee8db8
-- title:
--   RRCentre: has Deriv At gen W
-- statement:
--   The RRCentre construction uses the has Deriv At gen W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRCentre.lean#L75-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTRRCentre.lean#L75-L94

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.RRCentre.hasDerivAt_genW {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : (Fin r → ℂ) → Q.Mx k r → E} {U : Set ((Fin r → ℂ) × Q.Mx k r)} {F : (Fin r → ℂ) × Q.Mx k r → E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (he : ∀ y ∈ U, y.2 ∈ Q.Glev k r (Fin.last r) → Φ y.1 y.2 = F y)
    {x : (Fin r → ℂ) × Q.Mx k r} (hx : x ∈ U) (hxG : x.2 ∈ Q.Glev k r (Fin.last r)) (w : Fin (k + 1) → ℝ) :
    HasDerivAt (fun t : ℝ => Φ x.1 (x.2 * NormedSpace.exp ((t : ℂ) • genW k r w)))
      (fderiv ℝ F x ((0 : Fin r → ℂ), x.2 * genW k r w)) 0 := by sorry
