-- Prove2me | solution 1 for GlobalTheory.LKTrip.LevelExists.isCompact_intCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:38.531292+00:00
-- url     : https://prove2.me/submissions/09f6345f-1dd8-44db-bdeb-0caa09951f46

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
open GlobalTheory.LKTrip.LevelExists
namespace GlobalTheory.LKTrip.LevelExists
theorem _root_.solution (v : HeightOneSpectrum ℤ) :
    IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
  haveI : CompleteSpace (v.adicCompletionIntegers ℚ) :=
    (Valued.isClosed_valuationSubring (v.adicCompletion ℚ)).completeSpace_coe
  haveI : Finite (ℤ ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  haveI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ (GroundTheory.Global.residueFieldEquiv (K := ℚ) v).toEquiv
  have hc : CompactSpace (Valued.integer (v.adicCompletion ℚ)) :=
    Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mpr
      ⟨inferInstanceAs (CompleteSpace (v.adicCompletionIntegers ℚ)),
        inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers ℚ)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))⟩
  exact isCompact_iff_compactSpace.mpr hc
end GlobalTheory.LKTrip.LevelExists
