-- Prove2me | Theorems.hex_37.hex_dc.Thm_P2M_Formalism_FourierDecayAlt_P_PBE_integrand_aesm__da02ad86309b
-- name    : P2M_Formalism_FourierDecayAlt_P_PBE_integrand_aesm__da02ad86309b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:33:54.748894+00:00
-- url     : https://prove2.me/theorems/37dc308f-be9b-50ae-8330-bc870bccce3c
-- title:
--   P2 M Formalism Fourier Decay Alt P PBE integrand aesm  da02ad86309b: P2 M Formalism Fourier Decay Alt P PBE integrand aesm  da02ad86309b
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBE integrand aesm  da02ad86309b construction uses the P2 M Formalism Fourier Decay Alt P PBE integrand aesm  da02ad86309b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L19-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplyContinuousOn.lean#L19-L61

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_PBE_integrand_aesm__da02ad86309b (Bs : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} {U : Set (B.Mat k r)}
    (hU : ∀ p, Bs.inSS p → B.sgs p γ ∈ U)
    {F : B.Mat k r → (Wq →L[ℂ] Wp)} (hF : ContinuousOn F U) :
    AEStronglyMeasurable (D.orbIntegrand Bs γ F) Bs.μSS := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBE».«integrand_aesm'» := P2M_Formalism_FourierDecayAlt_P_PBE_integrand_aesm__da02ad86309b
