-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeChar0.inv_mem_regAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:23.51575+00:00
-- url     : https://prove2.me/submissions/ba07f1a2-7f88-4ce9-a142-722de25b39a2

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {q : Cpt ξ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeChar0
theorem _root_.solution [CharZero Ω] (h : ∀ n : ℕ, n ≠ 0 → unitAt ξ q (n : Ω)) {x : Ω} (hx : x ∈ regAt ξ q)
    (hi : IsIntegral ℤ x) : x⁻¹ ∈ regAt ξ q := by
  let A : Subalgebra ℚ Ω :=
    { (regAt ξ q).toSubsemiring with
      algebraMap_mem' := fun r => by
        show algebraMap ℚ Ω r ∈ regAt ξ q
        rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]
        exact mul_mem (intCast_mem _ _) (h _ r.den_nz).2.2 }
  exact Subalgebra.inv_mem_of_algebraic A (x := ⟨x, hx⟩) (hi.tower_top (A := ℚ)).isAlgebraic
end GlobalTheory.CompanionTheory.Ar.HodgeChar0
