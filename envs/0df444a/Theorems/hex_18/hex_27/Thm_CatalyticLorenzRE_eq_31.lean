-- Prove2me | Theorems.hex_18.hex_27.Thm_CatalyticLorenzRE_eq_31
-- name    : CatalyticLorenzRE.eq_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:01.072888+00:00
-- url     : https://prove2.me/theorems/18279856-2672-5d92-bdb1-c8aa2d28ac21
-- title:
--   Eq. (31) — catalytic Lorenz monotonicity + classical Lorenz continuity ⇔ 𝔻 = g(D) with g continuous nondecreasing
-- statement:
--   **Eq. (31)** (structural form and converse). (Forward) Every real-valued functional $\mathbb D$ on finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ that is catalytically Lorenz monotone and has Lorenz-continuous classical restriction satisfies $\mathbb D(\rho\|\sigma)=g(D(\rho\|\sigma))$ for some continuous nondecreasing $g:[0,\infty)\to\mathbb R$. (Converse) For every continuous nondecreasing $g:[0,\infty)\to\mathbb R$, the functional $g\circ D$ is catalytically Lorenz monotone and its classical restriction is Lorenz continuous.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - encoding: D(ρ‖σ) = Tr ρ(log₂ ρ − log₂ σ) (3) → `umegaki A = (Re Tr ρ ln ρ − Re Tr ρ ln σ)/ln 2`, matrix logarithms by functional calculus with ln 0 := 0; reason: under supp ρ ⊆ supp σ this is the paper's finite value (logarithms on supports)
--   - encoding: g : [0, ∞) → ℝ continuous nondecreasing → g : ℝ → ℝ with `ContinuousOn g (Ici 0)` and `MonotoneOn g (Ici 0)`; reason: D ⩾ 0 on every pair, so only g on [0,∞) enters; every g on [0,∞) extends to ℝ
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eq. (31), p. 6

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eq. (31)** (arXiv:2607.01712v4, Eq. (31), p. 6). Without normalization and expansibility,
catalytic Lorenz monotonicity and classical Lorenz continuity imply `𝔻(ρ‖σ) = g(D(ρ‖σ))` for a
continuous nondecreasing `g : [0, ∞) → ℝ`; conversely every such function of Umegaki relative
entropy is catalytically Lorenz monotone and has Lorenz-continuous classical restriction. -/
theorem eq_31 :
    (∀ D : Pair → ℝ, LorenzCont (restr D) → IsCatMono D →
      ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧ MonotoneOn g (Set.Ici 0) ∧
        ∀ A : Pair, A.IsQ → D A = g (umegaki A)) ∧
    (∀ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) → MonotoneOn g (Set.Ici 0) →
      IsCatMono (fun A => g (umegaki A)) ∧ LorenzCont (restr (fun A => g (umegaki A)))) := by sorry

end CatalyticLorenzRE
