-- Prove2me | solution 1 for P2M_GroundTheory_Global_pointCongr__eq_bd9125e0a6ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:11:25.77649+00:00
-- url     : https://prove2.me/submissions/02f19569-e631-4d7c-af3e-cf3484d37958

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
namespace GroundTheory.Global
theorem _root_.solution {F : Type*} [Field F] [DecidableEq F]
    {V₁ V₂ V₃ V₄ : WeierstrassCurve F} (h₁ : V₁ = V₂) (h₂ : V₂ = V₃) (h₃ : V₃ = V₄)
    (h₄ : V₁ = V₄) (P : V₁.toAffine.Point) :
    pointCongr h₃ (pointCongr h₂ (pointCongr h₁ P)) = pointCongr h₄ P := by
  subst h₁; subst h₂; subst h₃; rfl
end GroundTheory.Global
