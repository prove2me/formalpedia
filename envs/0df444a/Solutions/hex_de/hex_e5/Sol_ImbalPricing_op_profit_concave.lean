-- Prove2me | solution 1 for ImbalPricing.op_profit_concave
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:58:01.586459+00:00
-- url     : https://prove2.me/submissions/a3821d66-5ac5-43bf-ad87-f49d2e359c69

import Mathlib
import Definitions.hex_1c.hex_66.Def_ImbalPricing_Market
import Definitions.hex_f1.hex_db.Def_ImbalPricing_OPMechanism

open MeasureTheory ProbabilityTheory ImbalPricing

theorem closed_form_aux {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (M : Market Ω N)
    (hM : M.Standing) (d : Fin N → ℝ) (i : Fin N) :
    M.profitOP d i =
      M.α₁ * M.γ i * (1 - M.share - ∑ j, M.γ j * d j)
        - M.α₂ * M.γ i * d i * (∑ j, M.γ j * d j)
        + M.α₁ * M.γ i ^ 2 * (1 + d i) * d i
        + M.α₂ * M.γ i *
            (covariance M.ε (M.ν i) M.μ - ∑ j, M.γ j * covariance (M.ν j) (M.ν i) M.μ) := by
  have := hM.isProb
  have hε : Integrable M.ε M.μ := hM.ε_memLp.integrable one_le_two
  have hν : ∀ j, Integrable (M.ν j) M.μ := fun j => (hM.ν_memLp j).integrable one_le_two
  have hεν : Integrable (fun ω => M.ε ω * M.ν i ω) M.μ :=
    hM.ε_memLp.integrable_mul (hM.ν_memLp i)
  have hνν : ∀ j, Integrable (fun ω => M.ν j ω * M.ν i ω) M.μ :=
    fun j => (hM.ν_memLp j).integrable_mul (hM.ν_memLp i)
  have hcov : ∀ X Y : Ω → ℝ, ∫ ω, X ω ∂M.μ = 0 → ∫ ω, Y ω ∂M.μ = 0 →
      covariance X Y M.μ = ∫ ω, X ω * Y ω ∂M.μ := by
    intro X Y hX hY
    simp [covariance, hX, hY]
  set D := ∑ j, M.γ j * d j with hD
  set K := M.p1 d + M.α₂ * D - M.α₁ * M.L1i d i with hK
  have hL1 : M.L1 d = M.share + D := by
    simp only [Market.L1, Market.L1i, Market.share, hD, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ ω, M.p1 d * M.L1i d i + M.p2op d i ω * M.L2i d i ω =
      (M.p1 d * M.L1i d i - K * M.γ i * d i) + (K * M.γ i) * M.ν i ω
        + (M.α₂ * M.γ i) * (M.ε ω * M.ν i ω)
        - (M.α₂ * M.γ i) * ∑ j, M.γ j * (M.ν j ω * M.ν i ω)
        - (M.α₂ * M.γ i * d i) * M.ε ω
        + (M.α₂ * M.γ i * d i) * ∑ j, M.γ j * M.ν j ω := by
    intro ω
    have hL2 : M.L2 d ω = (∑ j, M.γ j * M.ν j ω) - D := by
      simp only [Market.L2, Market.L2i, hD, ← Finset.sum_sub_distrib, mul_sub]
    have hS : ∑ j, M.γ j * (M.ν j ω * M.ν i ω) = (∑ j, M.γ j * M.ν j ω) * M.ν i ω := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Market.p2op, Market.H2, Market.L2i, hL2, hS, hK]
    ring
  unfold Market.profitOP
  simp_rw [hpt]
  have hsum1 : Integrable (fun ω => ∑ j, M.γ j * (M.ν j ω * M.ν i ω)) M.μ :=
    integrable_finsetSum _ fun j _ => (hνν j).const_mul _
  have hsum2 : Integrable (fun ω => ∑ j, M.γ j * M.ν j ω) M.μ :=
    integrable_finsetSum _ fun j _ => (hν j).const_mul _
  rw [integral_add (by fun_prop) (hsum2.const_mul _), integral_sub (by fun_prop) (hε.const_mul _),
    integral_sub (by fun_prop) (hsum1.const_mul _),
    integral_add (by fun_prop) (hεν.const_mul _),
    integral_add (integrable_const _) ((hν i).const_mul _)]
  simp only [integral_const, integral_const_mul, probReal_univ, one_smul]
  rw [integral_finsetSum _ fun j _ => (hνν j).const_mul _,
    integral_finsetSum _ fun j _ => (hν j).const_mul _]
  simp only [integral_const_mul, hM.ε_mean, hM.ν_mean, mul_zero, Finset.sum_const_zero,
    hcov _ _ hM.ε_mean (hM.ν_mean i), fun j => hcov _ _ (hM.ν_mean j) (hM.ν_mean i)]
  simp only [hK, Market.p1, Market.H1, hL1, Market.L1i]
  ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (M : ImbalPricing.Market Ω N)
    (hM : M.Standing) (d : Fin N → ℝ) (i : Fin N) :
    ConcaveOn ℝ Set.univ (fun x => M.profitOP (Function.update d i x) i) ∧
      (M.α₁ < M.α₂ →
        StrictConcaveOn ℝ Set.univ (fun x => M.profitOP (Function.update d i x) i)) ∧
      HasDerivAt (fun x => M.profitOP (Function.update (0 : Fin N → ℝ) i x) i) 0 0 := by
  have hsum : ∀ (e : Fin N → ℝ) (x : ℝ), ∑ j, M.γ j * Function.update e i x j
      = M.γ i * x + ∑ j ∈ Finset.univ.erase i, M.γ j * e j := by
    intro e x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hq : ∀ (e : Fin N → ℝ), ∃ c, ∀ x, M.profitOP (Function.update e i x) i =
      c - (M.α₂ - M.α₁) * M.γ i ^ 2 * x ^ 2
        - M.α₂ * M.γ i * (∑ j ∈ Finset.univ.erase i, M.γ j * e j) * x := by
    intro e
    refine ⟨M.α₁ * M.γ i * (1 - M.share - ∑ j ∈ Finset.univ.erase i, M.γ j * e j)
        + M.α₂ * M.γ i *
          (covariance M.ε (M.ν i) M.μ - ∑ j, M.γ j * covariance (M.ν j) (M.ν i) M.μ), ?_⟩
    intro x
    rw [closed_form_aux M hM, hsum e x, Function.update_self]
    ring
  have hA : 0 ≤ (M.α₂ - M.α₁) * M.γ i ^ 2 :=
    mul_nonneg (sub_nonneg.2 hM.α₁_le_α₂) (sq_nonneg _)
  obtain ⟨c, hc⟩ := hq d
  set S := ∑ j ∈ Finset.univ.erase i, M.γ j * d j
  set A := (M.α₂ - M.α₁) * M.γ i ^ 2 with hAdef
  refine ⟨⟨convex_univ, ?_⟩, fun hlt => ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul, hc]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hA (sq_nonneg (x - y)))]
  · have hA' : 0 < A := mul_pos (sub_pos.2 hlt) (pow_pos (hM.γ_pos i) 2)
    intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul, hc]
    obtain rfl : b = 1 - a := by linarith
    have hxy' : 0 < (x - y) ^ 2 := by
      have : x - y ≠ 0 := sub_ne_zero.2 hxy
      positivity
    nlinarith [mul_pos (mul_pos ha hb) (mul_pos hA' hxy')]
  · obtain ⟨c0, hc0⟩ := hq 0
    have hfun : (fun x => M.profitOP (Function.update (0 : Fin N → ℝ) i x) i)
        = fun x => c0 - A * x ^ 2 := by
      funext x; rw [hc0 x]; simp
    rw [hfun]
    exact (((hasDerivAt_pow 2 (0 : ℝ)).const_mul A).const_sub c0).congr_deriv (by simp)
