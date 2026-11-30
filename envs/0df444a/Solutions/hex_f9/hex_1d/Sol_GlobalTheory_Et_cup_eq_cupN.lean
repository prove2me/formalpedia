-- Prove2me | solution 1 for GlobalTheory.Et.cup_eq_cupN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:41.25015+00:00
-- url     : https://prove2.me/submissions/9184d2a9-2e25-453e-91c7-a559ae7c9940

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory Enriched.FunctorCategory
open scoped MonoidalClosed
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [instance] FlatCoef.preservesFiniteLimits_tensorRight
variable [FlatCoef R]
namespace GlobalTheory.Et
theorem _root_.solution (X : Scheme.{0}) (i j : ℕ) : cup R X i j = cupN R X i j (i + j) rfl := rfl
end GlobalTheory.Et
