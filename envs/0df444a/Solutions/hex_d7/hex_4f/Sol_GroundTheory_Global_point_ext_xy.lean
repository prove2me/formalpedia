-- Prove2me | solution 1 for GroundTheory.Global.point_ext_xy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:11:20.427266+00:00
-- url     : https://prove2.me/submissions/ee139724-c627-405e-bfe7-4d6bb9c75a3a

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable {F : Type*} [Field F] [DecidableEq F]
variable {L : Type*} [Field L] [DecidableEq L]
namespace GroundTheory.Global
theorem _root_.solution {V : WeierstrassCurve F} {P Q : V.toAffine.Point} (h0 : P = 0 ↔ Q = 0)
    (hx : xOf V P = xOf V Q) (hy : yOf V P = yOf V Q) : P = Q := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (h0.1 rfl) (Point.some_ne_zero _)
  · exact absurd (h0.2 rfl) (Point.some_ne_zero _)
  · rw [Point.some.injEq]; exact ⟨hx, hy⟩
end GroundTheory.Global
