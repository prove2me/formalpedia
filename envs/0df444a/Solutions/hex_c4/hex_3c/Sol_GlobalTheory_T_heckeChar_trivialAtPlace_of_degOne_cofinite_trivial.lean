-- Prove2me | solution 1 for GlobalTheory.T.heckeChar_trivialAtPlace_of_degOne_cofinite_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:53:39.108253+00:00
-- url     : https://prove2.me/submissions/4b3ac226-35df-4fbd-b388-85b722a0738c

import Mathlib
import Definitions.hex_ec.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivial
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_3d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharTrivialAtPlaceOfDegOneCofiniteTrivialStatement
import Theorems.hex_09.hex_2e.Thm_GlobalTheory_HeckeFin_trivAt_of_degOne_cofinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] [Algebra.IsQuadraticExtension F E] (χ : Ideles E →* ℂˣ), IsHeckeChar E χ → (∀ᶠ w in Filter.cofinite, DegOne F w → TrivAt χ w) → (∀ x : (InfiniteAdeleRing E)ˣ, χ (infIdele E x) = 1) → ∀ w, TrivAt χ w := by
  first | exact @GlobalTheory.HeckeFin.trivAt_of_degOne_cofinite | exact GlobalTheory.HeckeFin.trivAt_of_degOne_cofinite | (intros; apply GlobalTheory.HeckeFin.trivAt_of_degOne_cofinite <;> assumption)
end _root_.GlobalTheory.T
