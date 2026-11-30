-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.kodairaNeron_bound_IIIstar_IIstar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:24:16.268132+00:00
-- url     : https://prove2.me/submissions/263367f8-0c38-49b3-8c07-d81302e80e7b

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Theorems.hex_18.hex_44.Thm_GroundTheory_Arith_Abelian_pi_sq_dvd_x_of_normal_form
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_f6.hex_bc.Thm_GroundTheory_Arith_Abelian_exists_of_notMem_E0Set
import Theorems.hex_6c.hex_d9.Thm_GroundTheory_Arith_Abelian_knBound_one
import Theorems.hex_23.hex_4a.Thm_GroundTheory_Arith_Abelian_knBound_two
import Theorems.hex_58.hex_9d.Thm_GroundTheory_Arith_Abelian_triple_cusp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) (h3 : π ^ 3 ∣ W.a₃) (h4 : π ^ 3 ∣ W.a₄)
    (h6 : π ^ 5 ∣ W.a₆) (hmin : ¬Scalable π W) : KNBound K W 2 := by
  have d2 : π ∣ W.a₂ := (dvd_pow_self π two_ne_zero).trans h2
  have d3 : π ∣ W.a₃ := (dvd_pow_self π three_ne_zero).trans h3
  have d4 : π ∣ W.a₄ := (dvd_pow_self π three_ne_zero).trans h4
  have d6 : π ∣ W.a₆ := (dvd_pow_self π (by norm_num : 5 ≠ 0)).trans h6
  by_cases h4' : π ^ 4 ∣ W.a₄
  · by_cases h6' : π ^ 6 ∣ W.a₆
    · exact absurd ⟨h1, h2, h3, h4', h6'⟩ hmin
    · refine (knBound_one K W fun P => ?_).mono K (by norm_num)
      by_contra hP
      obtain ⟨x, y, h, rfl, e, dx, dy⟩ := exists_of_notMem_E0Set K W hπ d3 d4 d6 hP
      obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := pi_sq_dvd_x_of_normal_form W hπ h1 h2 h3 h4 h6 e dx dy
      apply h6'
      obtain ⟨A₁, hA₁⟩ := h1
      obtain ⟨B₂, hB₂⟩ := h2
      obtain ⟨B₃, hB₃⟩ := h3
      obtain ⟨B₄, hB₄⟩ := h4'
      rw [equation_iff, hA₁, hB₂, hB₃, hB₄] at e
      exact ⟨Y ^ 2 + A₁ * X * Y + B₃ * Y - X ^ 3 - B₂ * X ^ 2 - B₄ * X, by linear_combination -e⟩
  · refine knBound_two K W fun P Q R hP hQ hR hs => ?_
    obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, -, -, -, e₁, e₂, e₃, dx₁, dy₁, dx₂, dy₂, dx₃, dy₃,
      ⟨L, rfl⟩, -, l1, -, -, -, v2, -⟩ := triple_cusp K W hπ h1 d2 d3 d4 d6 hP hQ hR hs
    obtain ⟨⟨X₁, rfl⟩, ⟨Y₁, rfl⟩⟩ := pi_sq_dvd_x_of_normal_form W hπ h1 h2 h3 h4 h6 e₁ dx₁ dy₁
    obtain ⟨⟨X₂, rfl⟩, -⟩ := pi_sq_dvd_x_of_normal_form W hπ h1 h2 h3 h4 h6 e₂ dx₂ dy₂
    obtain ⟨⟨X₃, rfl⟩, -⟩ := pi_sq_dvd_x_of_normal_form W hπ h1 h2 h3 h4 h6 e₃ dx₃ dy₃
    have hν : ν = π ^ 3 * (Y₁ - L * X₁) := by linear_combination -l1
    subst hν
    obtain ⟨A₁, hA₁⟩ := h1
    obtain ⟨B₃, hB₃⟩ := h3
    apply h4'
    rw [hA₁, hB₃] at v2
    exact ⟨X₁ * X₂ + X₁ * X₃ + X₂ * X₃ + 2 * L * (Y₁ - L * X₁) + A₁ * (Y₁ - L * X₁) + B₃ * L,
      by linear_combination -v2⟩
end GroundTheory.Arith.Abelian
