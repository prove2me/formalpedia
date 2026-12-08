-- Prove2me | Theorems.hex_29.hex_8c.Thm_LatticeLindbladSim_lemma_3_7
-- name    : LatticeLindbladSim.lemma_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:15.106119+00:00
-- url     : https://prove2.me/theorems/298cedce-8489-5412-aae9-0a44f6e38438
-- title:
--   Lemma 3.7 — diamond-norm bound on the vacuum-traced nested commutator super-operator
-- statement:
--   There are numerical constants $C_0,c_1,c_2,\xi_0>0$ such that for every $d$, every Lindbladian obeying Eqs. (1)–(2), all $M,M'\in\mathbb N$, edge sets $B,A_j,A'_j$, real times $t_j,s_j,t'_j,s'_j$, $0\le\tau'\le\tau$ and edges $e\ne f$, the linear map $\Phi(X)=\langle\!\langle I_E|(\prod_{j=1}^M\mathcal U_{A_j}(t_j,s_j))[\mathcal H_e(\tau'),\mathcal U_B(\tau',\tau)\mathcal H_f(\tau)\mathcal U_B(\tau,\tau')](\prod_{j=1}^{M'}\mathcal U_{A'_j}(t'_j,s'_j))|X,vac\rangle\!\rangle$ satisfies $\|\Phi\|_\diamond\le2C(2M+M')\exp(\xi_0^{-1}(v(2M+M')|\tau-\tau'|-d(e,f)))$, $C(K)=2C_0(8K^2+12K+2)$, $v(K)=c_1+c_2K$. $\Phi$ is the limit as $\eta\to0^+$ of the same map with the fields of $H_e(\tau')$, $H_f(\tau)$ smeared against symmetric boxes of width $2\eta$; the limit exists and obeys the bound.
--
--   Differences from the source:
--   - reading: the pointwise fields a_{α,e}(τ), a†_{α,e}(τ) inside H_e(τ) with the symmetric δ of Eq. (6) (Θ = ±1/2 at endpoints of a propagator window) → the fields smeared against the symmetric box (2η)⁻¹1_{[τ−η,τ+η]} (fieldH, annV, creV, characterized on exponential vectors) and the limit η → 0⁺, whose existence is part of the conclusion; reason: the pointwise expression has no meaning as an operator; the symmetric box is the symmetric δ-function of Eq. (6) (half of the box lies inside a window that ends at τ), and since the two fields belong to different edges no δ(0) arises; Φ maps system operators to system operators, so the limit is taken in the finite-dimensional space of such maps
--   - reading: C(·) of Lemma B.1 and v(·) of Lemma 3.5 → ∃ C₀ c₁ c₂ ξ₀ > 0 (numerical, before every other parameter), with C(K) = 2C₀(8K²+12K+2), v(K) = c₁ + c₂K; reason: separate items cannot share existential constants; the functional form of the bound is kept
--   - encoding: ∏_{j=1}^M 𝓤_{A_j}(t_j,s_j) (super-operator products, j = 1 leftmost) → conjugation by the operator product U_{A_1}(t_1,s_1)⋯U_{A_M}(t_M,s_M) (List.ofFn product, j = 1 leftmost); empty products are the identity; reason: a product of conjugations is the conjugation by the product
--   - encoding: d(e,f) → edgeDist x y = |x − y| − 1 for edges x ≠ y; reason: the minimum distance between the sites {x, x+1} and {y, y+1}
--   - encoding: diamond norm ‖S‖_◇ (sup over all reference dimensions) → platform RandomDimReduction.Channel.diamond: sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ S)(Y)‖₁ with reference dimension equal to the input dimension, unhalved, valued in ℝ≥0∞; reason: for linear maps a reference of the input dimension attains the supremum, so the value is the same; ℝ≥0∞ avoids a junk real supremum
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma 3.7, p. 10

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

set_option autoImplicit false

open Filter Topology
open scoped ENNReal

namespace LatticeLindbladSim

/-- **Lemma 3.7** (arXiv:2609.36203v1, p. 10). There are numerical constants `C₀, c₁, c₂, ξ₀ > 0` (those of
Lemma 3.5) such that for every Lindbladian obeying Eqs. (1)–(2), all `M, M'`, edge sets `B, A_j, A'_j`,
real times `t_j, s_j, t'_j, s'_j`, `0 ≤ τ' ≤ τ` and edges `e ≠ f`, the map
`Φ(X) = ⟪I_E|(∏_{j=1}^M 𝓤_{A_j}(t_j,s_j)) [𝓗_e(τ'), 𝓤_B(τ',τ)𝓗_f(τ)𝓤_B(τ,τ')] (∏_{j=1}^{M'} 𝓤_{A'_j}(t'_j,s'_j))|X, vac⟫`
satisfies `‖Φ‖_◇ ≤ 2C(2M + M') exp(ξ₀⁻¹(v(2M + M')|τ − τ'| − d(e,f)))`, `C(K) = 2C₀(8K² + 12K + 2)`,
`v(K) = c₁ + c₂K`. Rigorous form: `Φ` is the limit as `η → 0⁺` of the same map with the fields of
`H_e(τ')`, `H_f(τ)` smeared against symmetric boxes of width `2η` (the symmetric δ of Eq. (6)); the
limit exists and obeys the bound. -/
theorem lemma_3_7 :
    ∃ C₀ c₁ c₂ ξ₀ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < ξ₀ ∧
      ∀ (d n : ℕ) (D : LindbladData n d), D.Admissible →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (e : TestFn (Field n d) → F), IsFockRealization e →
      ∀ U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
        IsHPFamily D e U →
      ∀ (M M' : ℕ) (A : Fin M → Finset (Fin n)) (ts ss : Fin M → ℝ)
        (A' : Fin M' → Finset (Fin n)) (ts' ss' : Fin M' → ℝ)
        (B : Finset (Fin n)) (τ τ' : ℝ) (x y : Fin n), 0 ≤ τ' → τ' ≤ τ → x ≠ y →
        let V := (List.ofFn fun j : Fin M => U (A j) (ts j) (ss j)).prod
        let V' := (List.ofFn fun j : Fin M' => U (A' j) (ts' j) (ss' j)).prod
        let Φ (η : ℝ) (X : Op (Sys (n + 1) d)) : Op (Sys (n + 1) d) :=
          RankOnes.trE (RankOnes.ad V
            (RankOnes.nested (fieldH D e {x} τ' η) (U B τ' τ) (U B τ τ') (fieldH D e {y} τ η)
              ((Finset.univ.product Finset.univ).toList.map fun q =>
                (X q.1 q.2 • V' (prodVec (Pi.single q.1 1) (e 0)),
                  V' (prodVec (Pi.single q.2 1) (e 0))))))
        let K := 2 * M + M'
        ∃ Φ₀ : Op (Sys (n + 1) d) → Op (Sys (n + 1) d),
          Tendsto Φ (𝓝[>] 0) (𝓝 Φ₀) ∧
          RandomDimReduction.Channel.diamond Φ₀ ≤
            ENNReal.ofReal (2 * (2 * C₀ * (8 * (K : ℝ) ^ 2 + 12 * K + 2)) *
              Real.exp (((c₁ + c₂ * K) * |τ - τ'| - edgeDist x y) / ξ₀)) := by sorry

end LatticeLindbladSim
