-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceLastLevel.sz_contK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T20:12:56.976597+00:00
-- url     : https://prove2.me/submissions/5b800083-b795-4644-b5b6-5b0ff068361c

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceLastLevel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.Ux5
namespace Formalism.FourierDecayAlt.P.SliceLastLevel
theorem _root_.solution {r : ℕ} (s : ℕ) (K : Set (Fin r → ℂ)) (hK0 : ∀ c ∈ K, ∀ a, c a ≠ 0) :
    ContinuousOn (fun c : Fin r → ℂ => 2 * unitriangularFactorConstant c + ∑ a, ‖c a‖ + (s.factorial : ℝ) / ‖∏ a, c a‖) K := by
  have hp : ∀ (q : ℕ) (f : Fin q → Fin r), ContinuousOn (fun c : Fin r → ℂ => ‖∏ t, c (f t)‖) K :=
    fun q f => (continuous_finset_prod _ fun t _ => continuous_apply (f t)).norm.continuousOn
  have hne : ∀ (q : ℕ) (f : Fin q → Fin r), ∀ c ∈ K, ‖∏ t, c (f t)‖ ≠ 0 := fun q f c hc => by
    rw [norm_ne_zero_iff]; exact Finset.prod_ne_zero_iff.mpr fun t _ => hK0 c hc (f t)
  refine ((continuousOn_const.mul ?_).add ?_).add ?_
  · unfold unitriangularFactorConstant
    exact continuousOn_finset_sum _ fun i _ => continuousOn_const.div (hp _ _) (hne _ _)
  · exact continuousOn_finset_sum _ fun a _ => (continuous_apply a).norm.continuousOn
  · exact (continuousOn_const (c := (s.factorial : ℝ)) (s := K)).div (hp r id) (hne r id)
end Formalism.FourierDecayAlt.P.SliceLastLevel
