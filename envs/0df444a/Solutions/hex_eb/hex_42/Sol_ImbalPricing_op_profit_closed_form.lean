-- Prove2me | solution 1 for ImbalPricing.op_profit_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:42:08.831559+00:00
-- url     : https://prove2.me/submissions/9cb14760-bd39-46fe-8cb2-fa448d47278a

import Mathlib
import Definitions.hex_1c.hex_66.Def_ImbalPricing_Market
import Definitions.hex_f1.hex_db.Def_ImbalPricing_OPMechanism

open MeasureTheory ProbabilityTheory ImbalPricing

theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (M : Market Ω N)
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
