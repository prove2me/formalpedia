-- Prove2me | Theorems.hex_39.hex_0e.Thm_CatalyticLorenzRE_proposition_10
-- name    : CatalyticLorenzRE.proposition_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:22.700901+00:00
-- url     : https://prove2.me/theorems/390e043f-9b23-5eb5-b11c-c035f0ebe725
-- title:
--   Proposition 10 — a QLD with Lorenz-continuous additive classical restriction is additive with a classical factor and respects classical catalysis
-- statement:
--   **Proposition 10.** Let $\mathbb D$ be a real-valued QLD on finite-dimensional pairs with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ whose classical restriction is Lorenz continuous and additive ($\mathbb D(X\otimes Y)=\mathbb D(X)+\mathbb D(Y)$ for finite classical $X,Y$). Then (34) $\mathbb D(A\otimes Z)=\mathbb D(A)+\mathbb D(Z)$ for every quantum pair $A$ and finite classical pair $Z$; hence $A\otimes Z\succ_LB\otimes Z$ with $Z$ classical implies $\mathbb D(A)\ge\mathbb D(B)$ for all quantum $A,B$; and $X\otimes C\succ_LY\otimes C$ with $X,Y$ classical and any finite-dimensional catalyst $C$ (with the support condition) implies $\mathbb D(X)\ge\mathbb D(Y)$. Additivity on quantum pairs is not assumed.
--
--   Differences from the source:
--   - encoding: real-valued functional on finite-dimensional pairs (ρ,σ) with supp ρ ⊆ supp σ, of every dimension d ⩾ 1 → `D : Pair → ℝ` on raw data `(ι, ρ, σ)` (ι any finite type); every hypothesis and conclusion quantifies only over `Pair.IsQ` pairs (density matrices, range ρ ⊆ range σ); reason: ι = Fin d gives every dimension; values on other data never enter; the conditions only involve guessing probabilities and hockey-stick curves, which are invariant under relabelling ι; same instances
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
--   - reading: QLD (Definition 2), values unspecified → real-valued `D : Pair → ℝ`; reason: Lorenz continuity of the classical restriction is uniform continuity of a real function, and the brief records QLDs as real-valued
--   - encoding: classical catalyst; classical pair Z → a finite classical pair embedded diagonally (`Z.toPair`); reason: a commuting catalyst is equivalent to a classical one by simultaneous diagonalization (p. 6); 𝔻(Z) requires supp p ⊆ supp q
--   - encoding: additivity of the classical restriction (X ⊗ Y) → `IsAdditiveCl (restr D)` with the product pair `CPair.tensor` on Fin (n·m); reason: the classical product pair; relabelling the alphabet does not change the Lorenz class
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Proposition 10, p. 6

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Proposition 10** (arXiv:2607.01712v4, Proposition 10 and (34), p. 6). Let `𝔻` be a QLD with
Lorenz-continuous, additive classical restriction. Then `𝔻(A ⊗ Z) = 𝔻(A) + 𝔻(Z)` for every quantum
pair `A` and classical pair `Z`; hence `A ⊗ Z ≻_L B ⊗ Z` with `Z` classical implies
`𝔻(A) ⩾ 𝔻(B)`, and `X ⊗ C ≻_L Y ⊗ C` with `X, Y` classical and any quantum catalyst `C` implies
`𝔻(X) ⩾ 𝔻(Y)`. -/
theorem proposition_10 (D : Pair → ℝ) (hqld : IsQLD D) (hcont : LorenzCont (restr D))
    (hadd : IsAdditiveCl (restr D)) :
    (∀ A : Pair, A.IsQ → ∀ Z : CPair, Z.IsFin → D (A.tensor Z.toPair) = D A + D Z.toPair) ∧
    (∀ A B : Pair, A.IsQ → B.IsQ → ∀ Z : CPair, Z.IsFin →
      LorenzGE (A.tensor Z.toPair) (B.tensor Z.toPair) → D B ≤ D A) ∧
    (∀ X Y : CPair, X.IsFin → Y.IsFin → ∀ C : Pair, C.IsQ →
      LorenzGE (X.toPair.tensor C) (Y.toPair.tensor C) → D Y.toPair ≤ D X.toPair) := by sorry

end CatalyticLorenzRE
