-- Prove2me | Theorems.hex_2a.hex_7f.Thm_FeinbergLiang_ACOE_inventory_acoe_limit_policy
-- name    : FeinbergLiang.ACOE.inventory_acoe_limit_policy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:16:24.036588+00:00
-- url     : https://prove2.me/theorems/2a7f1036-6d81-4c3c-9a51-807bbe5ece5e
-- title:
--   Passing to the limit in the discounted optimality equations
-- statement:
--   Let $\alpha_n\uparrow1$ with $\alpha_1>\alpha^*$, a subsequence $\alpha_{n_k}$ with $(1-\alpha_{n_k})m_{\alpha_{n_k}}\to\ell<\infty$, and a finite continuous $\tilde u$ with $u_{\alpha_{n_k}}\to\tilde u$ uniformly on compacts. Then
--
--   $$\ell+\tilde u(x)\le c(x,a)+\int\tilde u\,dq(\cdot\mid x,a)\quad\text{for all }x,a,$$
--
--   and for every family of discount-optimal $(s'_\beta,S'_\beta)$ policies ($\beta\in(\alpha^*,1)$), the thresholds along the subsequence have convergent subsequences, and every limit $(s^*,S^*)$ satisfies $s^*\le S^*$ and
--
--   $$\ell+\tilde u(x)=c(x,\phi^*(x))+\int\tilde u\,dq(\cdot\mid x,\phi^*(x))$$
--
--   for the $(s^*,S^*)$ policy $\phi^*$.
--
--   This is the limit argument of Theorem 3.2(ii) and Theorems 4.4–4.5.
-- source:
--   Feinberg–Liang 2022, (3.12)–(3.13), Theorems 4.4, 4.5, pp. 574–580 (Feinberg–Liang 2022, On the optimality equation for average cost MDPs and its validity for inventory control, Ann. Oper. Res. 317, https://arxiv.org/abs/1609.08252)

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FeinbergLiang.ACOE

theorem inventory_acoe_limit_policy (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (ℓ : ℝ≥0∞)
    (hℓ : ℓ ≠ ⊤)
    (hℓt : Tendsto (fun k => ENNReal.ofReal (1 - α (ψ k)) * mDisc (inventoryMDP D) (α (ψ k)))
      atTop (𝓝 ℓ))
    (ũ : ℝ → ℝ≥0∞) (hũf : ∀ x, ũ x ≠ ⊤) (hũc : Continuous (fun x => (ũ x).toReal))
    (hconv : ∀ C : Set ℝ, IsCompact C →
      TendstoUniformlyOn (fun k x => (uRel (inventoryMDP D) (α (ψ k)) x).toReal)
        (fun x => (ũ x).toReal) atTop C) :
    (∀ x (a : ℝ≥0), ℓ + ũ x ≤ (inventoryMDP D).cost x a +
        ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, a))) ∧
    ∀ s' S' : ℝ → ℝ,
      (∀ β ∈ Set.Ico (0 : ℝ) 1, alphaStar D < (β : EReal) →
        s' β ≤ S' β ∧
        IsDiscOptimal (inventoryMDP D)
          (Policy.ofStationary (sSPolicy (s' β) (S' β)) (measurable_sSPolicy _ _)) β) →
      (∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ sS : ℝ × ℝ,
        Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS)) ∧
      ∀ ψ' : ℕ → ℕ, StrictMono ψ' → ∀ sS : ℝ × ℝ,
        Tendsto (fun k => (s' (α (ψ (ψ' k))), S' (α (ψ (ψ' k))))) atTop (𝓝 sS) →
        sS.1 ≤ sS.2 ∧ ∀ x, ℓ + ũ x = (inventoryMDP D).cost x (sSPolicy sS.1 sS.2 x) +
          ∫⁻ y, ũ y ∂((inventoryMDP D).q (x, sSPolicy sS.1 sS.2 x)) := by sorry

end FeinbergLiang.ACOE
