-- Prove2me | Theorems.hex_11.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_smooth_specMap_algebraMap_graphAlgebraAway
-- name    : FunctorialResolution.EmbeddedResolution.smooth_specMap_algebraMap_graphAlgebraAway
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T12:59:46.803887+00:00
-- url     : https://prove2.me/theorems/11d4ff0e-69ae-4d4b-aa4d-aabeb142d46c
-- title:
--   Embedded Resolution: smooth spec Map algebra Map graph Algebra Away
-- statement:
--   The Embedded Resolution construction uses the smooth spec Map algebra Map graph Algebra Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/GraphAlgebraSpecSmooth.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/GraphAlgebraSpecSmooth.lean#L13-L24

import Mathlib
import Definitions.hex_41.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_GraphAlgebra
import Definitions.hex_63.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_GraphAlgebraStandardSmooth
import Definitions.hex_88.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_GraphAlgebraSpecSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open CategoryTheory AlgebraicGeometry
variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem FunctorialResolution.EmbeddedResolution.smooth_specMap_algebraMap_graphAlgebraAway [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (GraphAlgebraAway f v)))) := by sorry
