-- Prove2me | solution 1 for GlobalTheory.T.coeffsInIdealOfPowerSeries_iff_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:40.816715+00:00
-- url     : https://prove2.me/submissions/a9e42592-5324-4bc2-bee2-8c9072dc584d

import Mathlib
import Definitions.hex_c4.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealOfPowerSeriesIffImage
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_72.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffsInIdealOfPowerSeriesIffImageStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b9.hex_be.Thm_GlobalTheory_series_in_ideal_iff_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B Q σ : Type) [CommRing B] [CommRing Q] [Algebra B Q] (N : Ideal B) (f : MvPowerSeries σ Q), (In N f ↔ ∃ s : MvPowerSeries σ B, (∀ α, coeff α s ∈ N) ∧ map (algebraMap B Q) s = f) ∧ ∀ g : MvPowerSeries σ Q, In N f → In N g → ∀ a : B, In N (f + algebraMap B Q a • g) ∧ In N (f - g) := by
  first | exact @GlobalTheory.series_in_ideal_iff_image | exact GlobalTheory.series_in_ideal_iff_image | (intros; apply GlobalTheory.series_in_ideal_iff_image <;> assumption)
end _root_.GlobalTheory.T
