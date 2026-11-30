-- Prove2me | Theorems.hex_40.hex_05.Thm_SATotalCoeffLB_L15_quad_complex_distance
-- name    : SATotalCoeffLB.L15.quad_complex_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:06:15.73338+00:00
-- url     : https://prove2.me/theorems/4005d242-3eaf-5b4e-92b3-554905b2d588
-- title:
--   Distance of the code on a quadripartite left-right Cayley complex
-- statement:
--   Let $G$ be a finite group, $A$ a finite index set with a map $\varphi:A\to G$, and $\lambda\ge0$ such that for all mean-zero $u,v:G\to\mathbb R$,
--   $$\Big|\sum_{g}\sum_{a}u(g)\,v(g\varphi(a))\Big|\le\lambda|A|\,\|u\|_2\|v\|_2 .$$
--   Let $C_0\subseteq\mathbb F_2^A$ be a linear code all of whose nonzero words have weight at least $\delta_0|A|$. Consider words $x:G\times A\times A\to\mathbb F_2$ (one bit per square $(g,a,b)$ of the quadripartite left-right Cayley complex, whose corners are $(g,00),(\varphi(a)g,10),(g\varphi(b),01),(\varphi(a)g\varphi(b),11)$) such that for every $g$ the local view $(a,b)\mapsto x(g,a,b)$ and for every $h$ the local view $(a,b)\mapsto x(\varphi(a)^{-1}h\varphi(b)^{-1},a,b)$ lie in $C_0\otimes C_0$ (all rows and all columns in $C_0$). If $x\ne0$ then
--
--   $$\#\{(g,a,b): x(g,a,b)\ne0\}\ \ge\ \delta_0^2(\delta_0-\lambda)\,|G|\,|A|^2 .$$
--
--   This is the distance bound of the Dinur–Evra–Livne–Lubotzky–Mozes code on a left-right Cayley complex, in the double-cover form that needs no "total no-conjugacy" condition.
-- source:
--   Dinur–Evra–Livne–Lubotzky–Mozes, Locally testable codes with constant rate, distance, and locality, arXiv:2111.04808, Lemma 4.4 (distance), adapted to the bipartite (quadripartite) double cover of the left-right Cayley complex with vertex set G×{0,1}^2 and squares G×A×A.

import Mathlib

namespace SATotalCoeffLB.L15

theorem quad_complex_distance {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A] (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) (δ₀ : ℝ)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (x : G → A → A → ZMod 2)
    (hx : (∀ g a, (fun b => x g a b) ∈ C₀) ∧ (∀ g b, (fun a => x g a b) ∈ C₀) ∧
      (∀ h a, (fun b => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
      (∀ h b, (fun a => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀))
    (hx0 : x ≠ 0) :
    δ₀ * δ₀ * (δ₀ - lam) * (Fintype.card G * Fintype.card A * Fintype.card A) ≤
      ((Finset.univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ 0).card : ℝ) := by sorry

end SATotalCoeffLB.L15
