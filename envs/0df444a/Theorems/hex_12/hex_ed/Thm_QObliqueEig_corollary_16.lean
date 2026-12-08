-- Prove2me | Theorems.hex_12.hex_ed.Thm_QObliqueEig_corollary_16
-- name    : QObliqueEig.corollary_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:16.997039+00:00
-- url     : https://prove2.me/theorems/12ed2ac0-c229-57b5-a5d8-f3a450d88f64
-- title:
--   Corollary 16 — quantum oblique eigenprojection for the half-plane
-- statement:
--   There are absolute constants $C>0$ and $k\in\mathbb N$ such that for every $N$, oracle ancilla register, known bounds $\alpha_A>0$, $c\ge1$, $\delta>0$, $\beta>0$ and $\varepsilon>0$, a fixed query algorithm with at most $C\frac{c\alpha_A\beta}{\delta}\log^k(2+\frac{c\alpha_A\beta}{\delta\varepsilon})$ queries (109) and normalization factor $\alpha_\Pi\le Cc\beta$ (108) block encodes with accuracy $\varepsilon$, from every exact block encoding of $A/\alpha_A$, the Riesz projector $\Pi_{\rm in}$ of every square matrix $A$ onto its right-half-plane invariant subspace with $\|\Pi_{\rm in}\|\le\beta$ whose compressions $A_{\rm in}$, $A_{\rm out}$ admit spectral sets $\mathcal K_{\rm in}\subseteq\{\Re z\ge\delta,|z|\le\alpha_A\}$, $\mathcal K_{\rm out}\subseteq\{\Re z\le-\delta,|z|\le\alpha_A\}$ with constant $c$ (107). In particular this holds (1) with $c=1+\sqrt2$ whenever $\mathcal W(A_{\rm in})\subseteq\{\Re z\ge\delta\}$ and $\mathcal W(A_{\rm out})\subseteq\{\Re z\le-\delta\}$; (2) with $c=\kappa_V$ whenever $A_{\rm in}$, $A_{\rm out}$ are diagonalizable with $\mathrm{Spec}(A_{\rm in})\subseteq\{\Re z\ge\delta\}$, $\mathrm{Spec}(A_{\rm out})\subseteq\{\Re z\le-\delta\}$ — in both cases without assuming $|z|\le\alpha_A$, which is automatic since $\|A\|\le\alpha_A$.
--
--   Differences from the source:
--   - reading: "the eigenprojection Π_in can be block encoded" block encodes the target with the stated normalization and O(·) queries → there is an absolute constant C > 0, quantified before the dimension N, the oracle ancilla register and every bound, such that for all known bounds there EXISTS a fixed QueryAlg (its workspace and unitaries depend only on N, the oracle ancilla and the bounds, never on the input matrix or the oracle) whose query count is at most C × the printed cost and whose normalization factor is at most C × the printed normalization, and which block encodes the target for every admissible input matrix and every exact block encoding of it; reason: complexity convention on p. 20 ("the parameters are known bounds … the algorithms use these bounds to choose their internal parameters"); the specific circuit is the proof witness, since its inversion step (Lemma 4, quoted from [14, 28]) is itself existential; quantifying C first keeps O(·) uniform
--   - reading: ‖Π_in‖, α_A, c, δ (and κ_V in clause 2) → known bounds: β ≥ ‖Π_in‖ replaces ‖Π_in‖ in the costs, and the cost/normalization parameters are the given bounds; reason: p. 20: "the stated costs hold with the bounds in place of the exact values"
--   - reading: log x (and polylog x) in the query counts → Real.log (2 + x) (polylog x := (Real.log (2 + x))^k with an absolute exponent k quantified with C); reason: keeps every bound positive for all ε > 0 and all parameter values; the same asymptotics as ε → 0
--   - encoding: queries to the block encoding → query gates between fixed unitaries, each the oracle or its adjoint, controlled on chosen workspace basis states (QueryAlg.run); the query count is the number of query gates; reason: Lemma 5 (p. 21) uses the controlled block encoding and its inverse; an uncontrolled query is the case ctrl ≡ true
--   - encoding: block encoding of X/α with normalization factor α and accuracy ε → IsBlockEnc / QueryAlg.Encodes: ‖α (⟨0|⊗I)U(|0⟩⊗I) − X‖ ≤ ε in spectral norm; the input oracle is exact (ε = 0); reason: definition on pp. 5–6 and 20
--   - encoding: spectra, numerical ranges and spectral sets of a compression A_in = AΠ_in (A_out, A_out⁻¹) → the same notions for the restriction of A to H_in = Im Π_in (H_out = Im(I − Π_in)) with the inherited inner product (inRestr, outRestr, outRestrInv = Ring.inverse of the restriction); reason: the convention stated on p. 22 after (51); the restriction to H_out is invertible, so Ring.inverse is the inverse
--   - encoding: Definition 1 requires c ≥ 1 of a spectral set → IsSpectralSet omits c ≥ 1, and the theorem assumes 1 ≤ c; reason: same instances
--   - encoding: g(B) for g analytic on a neighbourhood of K → holomorphic functional calculus by Hermite interpolation (holCalc/matFun/endFun); reason: for g analytic on an open set containing the spectrum this is the Riesz–Dunford value g(B) of p. 11 and p. 31
--   - encoding: the Riesz projector onto the right-half-plane invariant subspace → spectralProj A rhp, the spectral projector onto the generalized eigenspaces of the eigenvalues with ℜλ > 0; reason: by Lemma 1 the Riesz projector of a region is this projector; under (107) no eigenvalue lies on the imaginary axis
--   - encoding: "the condition |z| ≤ α_A is automatic" (clauses 1–2) → the clauses assume only the half-plane conditions, so the automatic bound is part of what must be proved; reason: as printed
--   - encoding: κ_V (48) → BlocksDiag A Π κ with a known bound κ ≥ 1; reason: taking κ := κ_V gives the source
-- source:
--   arXiv:2609.40254v1, Corollary 16, p. 33

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
import Definitions.hex_2c.hex_83.Def_QObliqueEig_QueryModel

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Corollary 16** (Quantum oblique eigenprojection for the half-plane; arXiv:2609.40254v1,
p. 33), in the known-bounds algorithm reading (p. 20). There are absolute constants `C > 0` and
`k ∈ ℕ` (the polylog exponent) such that for every `N`, oracle ancilla register and known bounds
`α_A > 0`, `c ≥ 1`, `δ > 0`, `β > 0` (an upper bound on `‖Π_in‖`), `ε > 0`, a fixed query algorithm
with at most `C (c α_A β/δ) log^k(2 + c α_A β/(δε))` queries (109) and normalization factor
`α_Π ≤ C cβ` (108) block encodes, with accuracy `ε`, the Riesz projector `Π_in` of every square
matrix `A` onto its right-half-plane invariant subspace with `‖Π_in‖ ≤ β`, whenever the compressions
`A_in`, `A_out` admit spectral sets `K_in ⊆ {ℜz ≥ δ, |z| ≤ α_A}`, `K_out ⊆ {ℜz ≤ −δ, |z| ≤ α_A}` with
constant `c` (107), from every exact block encoding of `A/α_A`. In particular this holds
1. with `c = 1 + √2` when `W(A_in) ⊆ {ℜz ≥ δ}` and `W(A_out) ⊆ {ℜz ≤ −δ}`;
2. with `c = κ_V` (48) when `A_in`, `A_out` are diagonalizable with `Spec(A_in) ⊆ {ℜz ≥ δ}`,
   `Spec(A_out) ⊆ {ℜz ≤ −δ}`;
in both cases without assuming `|z| ≤ α_A` (automatic, since `‖A‖ ≤ α_A`). -/
theorem corollary_16 :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αA c δ β ε : ℝ),
      0 < αA → 1 ≤ c → 0 < δ → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * (c * αA * β / δ) * Real.log (2 + c * αA * β / (δ * ε)) ^ k ∧
        αout ≤ C * (c * β) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, specNorm (spectralProj A rhp) ≤ β →
          (∃ Kin Kout : Set ℂ, HasSpectralSets A (spectralProj A rhp) Kin Kout c ∧ HalfPlaneSets Kin Kout δ αA) →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
            alg.Encodes (fun _ => O) a₀ id αout ε (spectralProj A rhp)) ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αA δ β ε : ℝ),
      0 < αA → 0 < δ → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * ((1 + Real.sqrt 2) * αA * β / δ) *
          Real.log (2 + (1 + Real.sqrt 2) * αA * β / (δ * ε)) ^ k ∧
        αout ≤ C * ((1 + Real.sqrt 2) * β) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, specNorm (spectralProj A rhp) ≤ β →
          numRangeIn A (spectralProj A rhp) ⊆ {z | δ ≤ z.re} → numRangeOut A (spectralProj A rhp) ⊆ {z | z.re ≤ -δ} →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
            alg.Encodes (fun _ => O) a₀ id αout ε (spectralProj A rhp)) ∧
    (∀ (N : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] (a₀ : Anc) (αA κ δ β ε : ℝ),
      0 < αA → 1 ≤ κ → 0 < δ → 0 < β → 0 < ε →
      ∃ (alg : QueryAlg Anc (Fin N) 1) (αout : ℝ),
        (alg.q : ℝ) ≤ C * (κ * αA * β / δ) * Real.log (2 + κ * αA * β / (δ * ε)) ^ k ∧
        αout ≤ C * (κ * β) ∧
        ∀ A : Matrix (Fin N) (Fin N) ℂ, specNorm (spectralProj A rhp) ≤ β →
          BlocksDiag A (spectralProj A rhp) κ → specIn A (spectralProj A rhp) ⊆ {z | δ ≤ z.re} →
          specOut A (spectralProj A rhp) ⊆ {z | z.re ≤ -δ} →
          ∀ O : Matrix (Anc × Fin N) (Anc × Fin N) ℂ, IsBlockEnc O a₀ αA 0 A →
            alg.Encodes (fun _ => O) a₀ id αout ε (spectralProj A rhp)) := by sorry

end QObliqueEig
