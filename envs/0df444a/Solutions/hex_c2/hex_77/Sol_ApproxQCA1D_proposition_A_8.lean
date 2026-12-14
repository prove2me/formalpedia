-- Prove2me | solution 1 for ApproxQCA1D.proposition_A_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:57:40.993594+00:00
-- url     : https://prove2.me/submissions/4f2b425c-13a0-4b4a-a34a-95cf1c1d61ff

import Mathlib
import Definitions.hex_9c.hex_80.Def_ApproxQCA1D_OpAlg

open ApproxQCA1D

namespace P2M_c27718f7

lemma mul_eq_one_symm_fd {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {a c : A}
    (h : a * c = 1) : c * a = 1 := by
  have hinj : Function.Injective (LinearMap.mulLeft ℂ c) := by
    intro x y hxy
    simp only [LinearMap.mulLeft_apply] at hxy
    calc x = a * c * x := by rw [h, one_mul]
      _ = a * (c * x) := mul_assoc _ _ _
      _ = a * (c * y) := by rw [hxy]
      _ = y := by rw [← mul_assoc, h, one_mul]
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  simp only [LinearMap.mulLeft_apply] at hd
  have had : a = d := by
    calc a = a * (c * d) := by rw [hd, mul_one]
      _ = d := by rw [← mul_assoc, h, one_mul]
  rw [had, hd]

end P2M_c27718f7

open P2M_c27718f7

theorem solution {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    (B : StarSubalgebra ℂ A) (u : A) (hu : u ∈ unitary A) (δ : ℝ) (hδ : 0 ≤ δ)
    (huB : NearMem u (B : Set A) δ) :
    ((2 + δ) * δ < 1 / 2 → ∃ v ∈ unitary A, v ∈ B ∧ ‖u - v‖ ≤ (5 + 2 * δ) * δ) ∧
      (δ ≤ 1 / 8 → ∃ v ∈ unitary A, v ∈ B ∧ ‖u - v‖ ≤ 6 * δ) := by
  have main : (2 + δ) * δ < 1 / 2 → ∃ v ∈ unitary A, v ∈ B ∧ ‖u - v‖ ≤ (3 + δ) * δ := by
    intro hsmall
    obtain ⟨b, hbB, hub⟩ := huB
    have hbB' : b ∈ B := hbB
    have hu1 : ‖u‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial A with h | h
      · simp [Subsingleton.elim u 0]
      · rw [CStarRing.norm_of_mem_unitary hu]
    have hub' : ‖u - b‖ ≤ δ := le_trans hub (mul_le_of_le_one_right hδ hu1)
    have hbn : ‖b‖ ≤ 1 + δ := by
      calc ‖b‖ = ‖u - (u - b)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖u‖ + ‖u - b‖ := norm_sub_le _ _
        _ ≤ 1 + δ := add_le_add hu1 hub'
    have hstaru : star u * u = 1 := hu.1
    have hxsa : IsSelfAdjoint (star b * b) := IsSelfAdjoint.star_mul_self b
    have hx1 : ‖star b * b - 1‖ ≤ (2 + δ) * δ := by
      have e : star b * b - 1 = star b * (b - u) + star (b - u) * u := by
        rw [show (1 : A) = star u * u from hstaru.symm, star_sub]
        noncomm_ring
      rw [e]
      calc ‖star b * (b - u) + star (b - u) * u‖
          ≤ ‖star b * (b - u)‖ + ‖star (b - u) * u‖ := norm_add_le _ _
        _ ≤ ‖star b‖ * ‖b - u‖ + ‖star (b - u)‖ * ‖u‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = ‖b‖ * ‖u - b‖ + ‖u - b‖ * ‖u‖ := by rw [norm_star, norm_star, norm_sub_rev]
        _ ≤ (1 + δ) * δ + δ * 1 := by gcongr
        _ = (2 + δ) * δ := by ring
    have hε2 : ‖star b * b - 1‖ < 1 / 2 := lt_of_le_of_lt hx1 hsmall
    -- spectrum of `star b * b`
    have hspec : ∀ t ∈ spectrum ℝ (star b * b), |t - 1| ≤ ‖star b * b - 1‖ := by
      intro t ht
      have h1 := norm_apply_le_norm_cfc (fun s : ℝ => s - 1) (star b * b) ht
      have e : cfc (fun s : ℝ => s - 1) (star b * b) = star b * b - 1 := by
        rw [cfc_sub (fun s : ℝ => s) (fun _ => (1 : ℝ)) (star b * b), cfc_id' ℝ (star b * b),
          cfc_const_one ℝ (star b * b)]
      rw [e] at h1
      simpa [Real.norm_eq_abs] using h1
    have hpos : ∀ t ∈ spectrum ℝ (star b * b), 1 / 2 < t := by
      intro t ht
      have h1 := hspec t ht
      rw [abs_le] at h1
      linarith
    -- the inverse square root
    have hgc : ContinuousOn (fun t : ℝ => (Real.sqrt t)⁻¹) (spectrum ℝ (star b * b)) := by
      apply ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn
      intro t ht
      have h1 := hpos t ht
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsc : ContinuousOn Real.sqrt (spectrum ℝ (star b * b)) :=
      Real.continuous_sqrt.continuousOn
    have hidc : ContinuousOn (fun t : ℝ => t) (spectrum ℝ (star b * b)) := continuousOn_id
    have hysa : IsSelfAdjoint (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star b * b)) :=
      IsSelfAdjoint.cfc
    have hyxy : cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star b * b) * (star b * b) *
        cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star b * b) = 1 := by
      have e1 : cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star b * b) * (star b * b) *
          cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star b * b) =
          cfc (fun t : ℝ => (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹) (star b * b) := by
        rw [cfc_mul (fun t : ℝ => (Real.sqrt t)⁻¹ * t) (fun t : ℝ => (Real.sqrt t)⁻¹)
            (star b * b) (hgc.mul hidc) hgc,
          cfc_mul (fun t : ℝ => (Real.sqrt t)⁻¹) (fun t : ℝ => t) (star b * b) hgc hidc,
          cfc_id' ℝ (star b * b)]
      rw [e1, cfc_congr (g := fun _ => (1 : ℝ))]
      · exact cfc_const_one ℝ (star b * b)
      · intro t ht
        have htp : 0 < t := by linarith [hpos t ht]
        have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htp).ne'
        have h2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt htp.le
        show (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹ = 1
        calc (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹
            = (Real.sqrt t)⁻¹ * (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by rw [h2]
          _ = ((Real.sqrt t)⁻¹ * Real.sqrt t) * (Real.sqrt t * (Real.sqrt t)⁻¹) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hs, mul_inv_cancel₀ hs, one_mul]
    have hym : cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star b * b) * cfc Real.sqrt (star b * b) = 1 := by
      rw [← cfc_mul (fun t : ℝ => (Real.sqrt t)⁻¹) Real.sqrt (star b * b) hgc hsc,
        cfc_congr (g := fun _ => (1 : ℝ))]
      · exact cfc_const_one ℝ (star b * b)
      · intro t ht
        have htp : 0 < t := by linarith [hpos t ht]
        have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htp).ne'
        show (Real.sqrt t)⁻¹ * Real.sqrt t = 1
        exact inv_mul_cancel₀ hs
    set y := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (star b * b) with hy
    set m := cfc Real.sqrt (star b * b) with hm
    set v := b * y with hv
    have hvv : star v * v = 1 := by
      rw [hv, star_mul, hysa.star_eq]
      calc y * star b * (b * y) = y * (star b * b) * y := by simp only [mul_assoc]
        _ = 1 := hyxy
    have hvv' : v * star v = 1 := mul_eq_one_symm_fd hvv
    have hvU : v ∈ unitary A := ⟨hvv, hvv'⟩
    -- membership in `B`
    have hBc : IsClosed (B : Set A) :=
      Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule B.toSubalgebra)
    have hxB : star b * b ∈ B := mul_mem (star_mem hbB') hbB'
    have hyB : y ∈ B := cfc_mem (𝕜' := ℂ) (fun t : ℝ => (Real.sqrt t)⁻¹) hxB
    have hvB : v ∈ B := mul_mem hbB' hyB
    -- norm estimate
    have hm1 : ‖m - 1‖ ≤ ‖star b * b - 1‖ := by
      have e : m - 1 = cfc (fun t : ℝ => Real.sqrt t - 1) (star b * b) := by
        rw [cfc_sub Real.sqrt (fun _ => (1 : ℝ)) (star b * b), cfc_const_one ℝ (star b * b)]
      rw [e]
      apply norm_cfc_le (norm_nonneg _)
      intro t ht
      have htp : 0 < t := by linarith [hpos t ht]
      have h1 := hspec t ht
      rw [Real.norm_eq_abs]
      have hsq : t - 1 = (Real.sqrt t - 1) * (Real.sqrt t + 1) := by
        have h3 := Real.sq_sqrt htp.le
        nlinarith [h3]
      have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
      calc |Real.sqrt t - 1| ≤ |Real.sqrt t - 1| * (Real.sqrt t + 1) := by
            nlinarith [abs_nonneg (Real.sqrt t - 1)]
        _ = |t - 1| := by
            rw [hsq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt t + 1)]
        _ ≤ ‖star b * b - 1‖ := h1
    have hbv : b - v = v * (m - 1) := by
      rw [mul_sub, mul_one, hv, mul_assoc, hym, mul_one]
    have hnv : ‖b - v‖ ≤ ‖star b * b - 1‖ := by
      rw [hbv]
      have h1 : ‖v * (m - 1)‖ = ‖m - 1‖ := CStarRing.norm_coe_unitary_mul ⟨v, hvU⟩ (m - 1)
      rw [h1]
      exact hm1
    refine ⟨v, hvU, hvB, ?_⟩
    calc ‖u - v‖ = ‖(u - b) + (b - v)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖u - b‖ + ‖b - v‖ := norm_add_le _ _
      _ ≤ δ + (2 + δ) * δ := add_le_add hub' (hnv.trans hx1)
      _ = (3 + δ) * δ := by ring
  constructor
  · intro h
    obtain ⟨v, hv, hvB, hn⟩ := main h
    exact ⟨v, hv, hvB, hn.trans (by nlinarith)⟩
  · intro h
    have h' : (2 + δ) * δ < 1 / 2 := by nlinarith
    obtain ⟨v, hv, hvB, hn⟩ := main h'
    exact ⟨v, hv, hvB, hn.trans (by nlinarith)⟩
