-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.lift_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:33.395129+00:00
-- url     : https://prove2.me/submissions/0912057a-3f8c-4d62-b99b-fa3685ce9134

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_57.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_eq_fderiv_of_locally_additive
import Theorems.hex_61.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_exists_small_fraction
import Theorems.hex_c8.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_nsmul_inv_smul
import Theorems.hex_94.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_map_nsmul_of_add
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : A → Type*} [∀ b, Group (P b)]
    (ex : ∀ b, F → P b) (u : ∀ b, E → P b) (k : A × E → F) {W : Set A} (hW : IsOpen W) {r r₀ : ℝ}
    (hr : 0 < r) (hr₀ : 0 < r₀)
    (hex : ∀ b ∈ W, ∀ z w, ex b (z + w) = ex b z * ex b w)
    (hu : ∀ b ∈ W, ∀ z w, u b (z + w) = u b z * u b w)
    (hinj : ∀ b ∈ W, ∀ w ∈ ball (0 : F) r₀, ∀ w' ∈ ball (0 : F) r₀, ex b w = ex b w' → w = w')
    (hk : ∀ b ∈ W, ∀ z ∈ ball (0 : E) r,
      DifferentiableAt ℂ k (b, z) ∧ u b z = ex b (k (b, z)) ∧ k (b, z) ∈ ball (0 : F) (r₀ / 2)) :
    ∃ hl : A → (E →ₗ[ℂ] F), (∀ b ∈ W, ∀ z, ex b (hl b z) = u b z) ∧
      ∀ z, DifferentiableOn ℂ (fun b => hl b z) W := by
  have hr2 : 0 < r / 2 := by linarith
  have hsub : ∀ z ∈ ball (0 : E) (r / 2), z ∈ ball (0 : E) r :=
    fun z hz => ball_subset_ball (by linarith) hz
  have hdz : ∀ b ∈ W, DifferentiableOn ℂ (fun z => k (b, z)) (ball (0 : E) r) := by
    intro b hb z hz
    exact ((hk b hb z hz).1.comp z
      ((differentiableAt_const b).prodMk differentiableAt_id)).differentiableWithinAt
  have hadd : ∀ b ∈ W, ∀ z ∈ ball (0 : E) (r / 2), ∀ w ∈ ball (0 : E) (r / 2),
      k (b, z + w) = k (b, z) + k (b, w) := by
    intro b hb z hz w hw
    have hzw : z + w ∈ ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hz hw ⊢
      calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
        _ < r := by linarith
    obtain ⟨-, hu1, hb1⟩ := hk b hb (z + w) hzw
    obtain ⟨-, hu2, hb2⟩ := hk b hb z (hsub z hz)
    obtain ⟨-, hu3, hb3⟩ := hk b hb w (hsub w hw)
    refine hinj b hb _ (ball_subset_ball (by linarith) hb1) _ ?_ ?_
    · rw [mem_ball_zero_iff] at hb2 hb3 ⊢
      calc ‖k (b, z) + k (b, w)‖ ≤ ‖k (b, z)‖ + ‖k (b, w)‖ := norm_add_le _ _
        _ < r₀ := by linarith
    · rw [hex b hb, ← hu1, ← hu2, ← hu3, hu b hb]
  have hkfd : ∀ b ∈ W, ∀ z ∈ ball (0 : E) (r / 2), k (b, z) = fderiv ℂ (fun z => k (b, z)) 0 z :=
    fun b hb => eq_fderiv_of_locally_additive (k := fun z => k (b, z)) hr (hdz b hb) (hadd b hb)
  let L : A → (E →L[ℂ] F) := fun b => fderiv ℂ (fun z => k (b, z)) 0
  have hkey : ∀ b ∈ W, ∀ z : E, ∀ N : ℕ, 0 < N → (N : ℂ)⁻¹ • z ∈ ball (0 : E) (r / 2) →
      L b z = (N : ℂ) • k (b, (N : ℂ)⁻¹ • z) := by
    intro b hb z N hN hz
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc L b z = L b ((N : ℂ) • ((N : ℂ)⁻¹ • z)) := by
          rw [smul_smul, mul_inv_cancel₀ hNc, one_smul]
      _ = (N : ℂ) • L b ((N : ℂ)⁻¹ • z) := map_smul _ _ _
      _ = (N : ℂ) • k (b, (N : ℂ)⁻¹ • z) := by rw [hkfd b hb _ hz]
  refine ⟨fun b => (L b : E →ₗ[ℂ] F), ?_, ?_⟩
  · intro b hb z
    obtain ⟨N, hN, hNz⟩ := exists_small_fraction z hr2
    have hz' : (N : ℂ)⁻¹ • z ∈ ball (0 : E) (r / 2) := mem_ball_zero_iff.mpr hNz
    obtain ⟨-, hue, -⟩ := hk b hb _ (hsub _ hz')
    show ex b (L b z) = u b z
    rw [hkey b hb z N hN hz', Nat.cast_smul_eq_nsmul ℂ, map_nsmul_of_add (ex b) (hex b hb), ← hue,
      ← map_nsmul_of_add (u b) (hu b hb), nsmul_inv_smul z hN]
  · intro z
    obtain ⟨N, hN, hNz⟩ := exists_small_fraction z hr2
    have hz' : (N : ℂ)⁻¹ • z ∈ ball (0 : E) (r / 2) := mem_ball_zero_iff.mpr hNz
    have hD : DifferentiableOn ℂ (fun b => (N : ℂ) • k (b, (N : ℂ)⁻¹ • z)) W := by
      intro b hb
      exact (((hk b hb _ (hsub _ hz')).1.comp b
        (differentiableAt_id.prodMk (differentiableAt_const _))).const_smul (N : ℂ)).differentiableWithinAt
    refine hD.congr fun b hb => ?_
    show L b z = _
    exact hkey b hb z N hN hz'
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
