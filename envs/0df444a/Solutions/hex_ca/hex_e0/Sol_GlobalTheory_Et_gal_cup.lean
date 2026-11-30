-- Prove2me | solution 1 for GlobalTheory.Et.gal_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:21.31308+00:00
-- url     : https://prove2.me/submissions/3b97d608-c0a7-449f-9bf9-9ca70dcc91ef

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify
import Theorems.hex_aa.hex_cf.Thm_GlobalTheory_Et_pull_cup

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
theorem _root_.solution {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of k)) (i j : ℕ) (σ : Ω ≃ₐ[k] Ω) (a : H R i (geom Ω p)) (b : H R j (geom Ω p)) :
    gal R Ω p (i + j) σ (cup R (geom Ω p) i j a b) = cup R (geom Ω p) i j (gal R Ω p i σ a) (gal R Ω p j σ b) :=
  pull_cup R _ i j a b
end GlobalTheory.Et
