-- Prove2me | Theorems.hex_1f.hex_cd.Thm_BKMultiUnit_large_market_feasibility
-- name    : BKMultiUnit.large_market_feasibility
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:24:38.247802+00:00
-- url     : https://prove2.me/theorems/1fcd5943-b458-5e2f-b905-e4fce090bc94
-- title:
--   Matching bidder-rate tests for a rounded supply fraction
-- statement:
--   Fix $0<\alpha\le1$, $0<\Gamma<1$ and a fraction $\Gamma\le\beta\le1$ of available supply. Write $\sigma=\beta\alpha$. For $0<\lambda\le1$ put $p=(1-\lambda)^{1/\lambda}$, $B=\lambda(1-\lambda)^{(1-\lambda)/\lambda}$ and $H(z)=(1+Bz)^{1/\lambda}$. For MHR laws take $p=B=1/e$ and $H(z)=e^{z/e}$. Define
--   $$
--   L=\max\{\sigma H(\Gamma/\sigma)-1,0\}\,\mathbf1_{\{p\le\alpha\}}.
--   $$
--   Every bidder rate $x>L$ eventually suffices for supply $\lceil\beta\lceil\alpha n\rceil\rceil$ uniformly over all regularity-class members. For each $0\le x<L$, a single law in the class eventually defeats every supply between $\sigma n$ and $n$ and every increment at most $xn$, whenever the original supply is between $\alpha n$ and $n$.
--
--   The cases $\beta=1$ and $\beta=\Gamma$ give the ordinary and supply-limiting competition bounds before taking integer minima.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Theorems 4.2 (pp. 17–18) and 5.2 (p. 26), with proof of Theorem 5.2 pp. 51–53. The intermediate supply fraction interpolates the two source choices.

import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem BKMultiUnit.large_market_feasibility (l α Γ β : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (hα : α ∈ Ioc (0:ℝ) 1)
    (hΓ : Γ ∈ Ioo (0:ℝ) 1) (hβ : β ∈ Icc Γ 1) :
    let σ := β*α
    let p := if l=0 then 1/Real.exp 1 else (1-l)^(1/l)
    let B := if l=0 then 1/Real.exp 1 else l*(1-l)^((1-l)/l)
    let L := if p ≤ α then max (σ*(if l=0 then Real.exp (B*(Γ/σ)) else (1+B*(Γ/σ))^(1/l))-1) 0 else 0
    (∀ x : ℝ, L < x → ∀ᶠ n : ℕ in atTop, ∀ μ ∈ lambdaRegClass l,
      ENNReal.ofReal Γ * revOPT ⌈α*n⌉₊ n μ ≤ revVCG ⌈β*(⌈α*n⌉₊:ℝ)⌉₊ (n+⌈x*n⌉₊) μ) ∧
    (∀ x : ℝ, 0 ≤ x → x < L → ∃ μ ∈ lambdaRegClass l,
      ∀ᶠ n : ℕ in atTop, ∀ m s k : ℕ, α*n ≤ m → m ≤ n → σ*n ≤ s → s ≤ n → (k:ℝ) ≤ x*n →
        ¬ ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ) := by sorry
