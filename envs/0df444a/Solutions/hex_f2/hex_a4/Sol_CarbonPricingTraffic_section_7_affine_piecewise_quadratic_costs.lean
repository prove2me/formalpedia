-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_piecewise_quadratic_costs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:06:21.537652+00:00
-- url     : https://prove2.me/submissions/fcfee2e2-6802-4d3a-a410-b35cb8b0d5e9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_58.hex_4a.Thm_CarbonPricingTraffic_section_7_affine_curve_piecewise_affine
import Theorems.hex_a3.hex_27.Thm_CarbonPricingTraffic_section_7_affine_emission_price_sensitivity

namespace CarbonPricingTraffic.PQ

lemma G1_affine (N : Inst) (g0 : N.Path → ℝ) (x : ℝ → N.Flow) (I : Set ℝ)
    (h : AffineOnSet x I) : ∃ c d : ℝ, ∀ s ∈ I, N.G1 g0 (x s) = c + s * d := by
  obtain ⟨α, β, hαβ⟩ := h
  refine ⟨∑ p, g0 p * α p, ∑ p, g0 p * β p, fun s hs => ?_⟩
  rw [hαβ s hs]
  simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma travel_quadratic (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) (x : ℝ → N.Flow) (I : Set ℝ)
    (h : AffineOnSet x I) : ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₂ ∧ ∀ s ∈ I,
      ∑ p, (∑ q, A p q * x s q + b p) * x s p = a₀ + a₁ * s + a₂ * s ^ 2 := by
  obtain ⟨α, β, hαβ⟩ := h
  set u : N.Path → ℝ := fun p => ∑ q, A p q * α q + b p
  set v : N.Path → ℝ := fun p => ∑ q, A p q * β q
  refine ⟨∑ p, u p * α p, ∑ p, (u p * β p + v p * α p), ∑ p, β p * v p, ?_, fun s hs => ?_⟩
  · by_cases hβ : β = 0
    · simp [hβ]
    · exact (hA β hβ).le
  rw [hαβ s hs]
  have e : ∀ p, ∑ q, A p q * (α + s • β) q + b p = u p + s * v p := by
    intro p
    simp only [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_right_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [Finset.sum_congr rfl (fun p _ => by rw [e p])]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

end CarbonPricingTraffic.PQ

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let Θ : ℝ → ℝ := fun l => ∑ p, τ (xf l) p * xf l p
      let R : ℝ → ℝ := fun l => l * N.G1 g0 (xf l)
      ∃ n : ℕ, n ≤ 2 * 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        AffineOnSet xf (Set.Ici (t (Fin.last n))) ∧
        (∀ k : Fin n, ∃ a₀ a₁ a₂ r₁ r₂ : ℝ, 0 ≤ a₂ ∧ r₂ ≤ 0 ∧
          ∀ s ∈ Set.Icc (t k.castSucc) (t k.succ),
            Θ s = a₀ + a₁ * s + a₂ * s ^ 2 ∧ R s = r₁ * s + r₂ * s ^ 2) ∧
        (∃ a₀ a₁ a₂ r₁ r₂ : ℝ, 0 ≤ a₂ ∧ r₂ ≤ 0 ∧
          ∀ s ∈ Set.Ici (t (Fin.last n)),
            Θ s = a₀ + a₁ * s + a₂ * s ^ 2 ∧ R s = r₁ * s + r₂ * s ^ 2) := by
  intro τ
  obtain ⟨xf, hu, n, hn, hcont, t, ht0, htm, hpc, htl⟩ :=
    section_7_affine_curve_piecewise_affine N A b g0 hA
  obtain ⟨m, -, hsens⟩ := section_7_affine_emission_price_sensitivity N A b g0 hA
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  have anti : ∀ l₁ l₂, l₁ ≤ l₂ → N.G1 g0 (xf l₂) ≤ N.G1 g0 (xf l₁) := fun l₁ l₂ h =>
    (hsens l₁ l₂ h (xf l₁) (hmem l₁) (xf l₂) (hmem l₂)).1
  -- generic: on a set with two points `a < a'`, both data are available
  have piece : ∀ I : Set ℝ, ∀ a a' : ℝ, a ∈ I → a' ∈ I → a < a' → AffineOnSet xf I →
      ∃ a₀ a₁ a₂ r₁ r₂ : ℝ, 0 ≤ a₂ ∧ r₂ ≤ 0 ∧ ∀ s ∈ I,
        ∑ p, τ (xf s) p * xf s p = a₀ + a₁ * s + a₂ * s ^ 2 ∧
          s * N.G1 g0 (xf s) = r₁ * s + r₂ * s ^ 2 := by
    intro I a a' ha ha' hlt hI
    obtain ⟨a₀, a₁, a₂, h2, hq⟩ := PQ.travel_quadratic N A b hA xf I hI
    obtain ⟨c, d, hcd⟩ := PQ.G1_affine N g0 xf I hI
    have hd : d ≤ 0 := by
      have h1 := anti a a' hlt.le
      rw [hcd a ha, hcd a' ha'] at h1
      nlinarith
    refine ⟨a₀, a₁, a₂, c, d, h2, hd, fun s hs => ⟨hq s hs, ?_⟩⟩
    rw [hcd s hs]; ring
  refine ⟨xf, hu, n, hn, t, ht0, htm, hpc, htl, fun k => ?_, ?_⟩
  · have hlt : t k.castSucc < t k.succ := htm Fin.castSucc_lt_succ
    exact piece _ _ _ ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt (hpc k)
  · exact piece _ (t (Fin.last n)) (t (Fin.last n) + 1) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by linarith)) (by linarith) htl
