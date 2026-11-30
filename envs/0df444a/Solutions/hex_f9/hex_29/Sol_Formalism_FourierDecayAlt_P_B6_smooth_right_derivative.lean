-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B6.smooth_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T00:47:55.440324+00:00
-- url     : https://prove2.me/submissions/d63c7a3d-f2f7-4521-8d12-fcdc7e743586

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_dd.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralZeroFrequencyInvariant
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Theorems.hex_61.hex_c9.Thm_P2M_Formalism_FourierDecayAlt_P_B6_contDiff_mul_right__d5309e458f6d
import Theorems.hex_c8.hex_01.Thm_Formalism_FourierDecayAlt_P_B6_hasDerivAt_right_flow_dilation_generator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.B6
theorem _root_.solution {n : ℕ} {f : Mat k r → E} (h : CkOn ((n + 1 : ℕ) : ℕ∞) (GV k r) f) :
    CkOn (n : ℕ∞) (GV k r) (Rr f) := by
  intro g₀ hg₀
  obtain ⟨U, f', hU, hgU, hf', he⟩ := h g₀ hg₀
  refine ⟨U, fun g => fderiv ℝ f' g (g * X0 k r), hU, hgU, ?_, ?_⟩
  · exact ContDiffOn.clm_apply (hf'.fderiv_of_isOpen hU (m := ((n : ℕ∞) : WithTop ℕ∞)) (by norm_cast))
      (contDiff_mul_right' (X0 k r)).contDiffOn
  · intro g hgU' hg
    have hd : DifferentiableAt ℝ f' g :=
      (hf'.differentiableOn (by norm_cast)).differentiableAt (hU.mem_nhds hgU')
    exact (hasDerivAt_right_flow_dilation_generator hU hgU' hg hd he).deriv
end Formalism.FourierDecayAlt.P.B6
