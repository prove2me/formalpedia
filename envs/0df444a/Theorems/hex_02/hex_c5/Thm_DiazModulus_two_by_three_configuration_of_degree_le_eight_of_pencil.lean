-- Prove2me | Theorems.hex_02.hex_c5.Thm_DiazModulus_two_by_three_configuration_of_degree_le_eight_of_pencil
-- name    : DiazModulus.two_by_three_configuration_of_degree_le_eight_of_pencil
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:17.145707+00:00
-- url     : https://prove2.me/theorems/02c589b6-501e-5369-90d8-38e6db73b724
-- title:
--   Theorem D, Step 7, end: F ⊆ P₈, dim F = 6, w·P₂ ⊆ F, deg w = 6, and π₀, g ∈ P₂ with dim{ζ : π₀ζ, gζ ∈ S} ≥ 2 give a 2 × 3 configuration
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $F \subseteq P_8$ a subspace of dimension $6$, $w$ of degree exactly $6$ with $wz \in F$ for every $z \in P_2$, $f_0$ coprime to $w$, and $S = \{s \in A : s \bar f_0 = \bar f \text{ for some } f \in F\}$. Let $\pi_0, g$ be linearly independent of degree at most $2$ with $\dim\{\zeta \in A : \bar\pi_0 \zeta \in S,\ \bar g \zeta \in S\} \ge 2$. Then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 7, end (back in P₈, F is the full preimage of S, so span(π₀, g) and Z form a configuration). Proved from DiazModulus.finrank_ratio_mod_add_finrank_mul_mem_eq, DiazModulus.two_by_three_configuration_of_pencil_kernel and DiazModulus.finrank_adjoinRoot_eq_natDegree. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 7 (back in `P_8`): `F` is the full preimage of `S`, so `π₀Z, gZ ⊆ F` with `dim Z ≥ 3`. -/
theorem two_by_three_configuration_of_degree_le_eight_of_pencil {k : Type*} [Field k] (F : Submodule k k[X]) (hF : F ≤ degreeLT k 9)
    (hdim : Module.finrank k F = 6) (w f₀ : k[X]) (hw : w.natDegree = 6) (hf₀ : IsCoprime f₀ w)
    (hwF : ∀ z ∈ degreeLT k 3, w * z ∈ F)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀)
    (π₀ g : k[X]) (hπ₀ : π₀.natDegree ≤ 2) (hg : g.natDegree ≤ 2)
    (hind : LinearIndependent k ![π₀, g])
    (hker : 2 ≤ Module.finrank k ↥(S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w π₀)) ⊓ S.comap (LinearMap.mulLeft k (AdjoinRoot.mk w g)))) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
