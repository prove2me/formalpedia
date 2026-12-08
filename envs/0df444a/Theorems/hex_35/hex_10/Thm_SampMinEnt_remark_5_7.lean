-- Prove2me | Theorems.hex_35.hex_10.Thm_SampMinEnt_remark_5_7
-- name    : SampMinEnt.remark_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:51.392981+00:00
-- url     : https://prove2.me/theorems/35105e32-44a7-5bfa-98e7-c46b41eb3d57
-- title:
--   Remark 5.7, p. 25 — $\mathrm{id}_{\operatorname{supp}(\rho^\alpha_{ADF})}\le Q^\alpha_{AD}\otimes\mathrm{id}_F$ and $Q^\alpha_{AD}\le\mathrm{id}_{\operatorname{supp}(\rho_{AD})}$
-- statement:
--   For the split states of Lemma 5.4 and any factorization $H_{BC}\cong H_F\otimes H_G$ (a bijection of product bases $b\times c\simeq f\times g$): $\mathrm{id}_{\operatorname{supp}(\rho^\alpha_{ADF})}\le Q^\alpha_{AD}\otimes\mathrm{id}_F$ and $Q^\alpha_{AD}\le\mathrm{id}_{\operatorname{supp}(\rho_{AD})}$, for every $\alpha\in[m]$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - reading: Q^α_AD = Σ over the Schmidt vectors of (36) → the spectral projector onto ]µ_α, µ_{α−1}] ∩ ]0, ∞[; reason: a Schmidt decomposition has positive coefficients; if the kernel of ρ_AD/σ_C were added to Q^m, the second inequality would fail (A, B, C trivial, D = ℂ², Ψ = |0⟩, m = 1)
--   - generalization: F ⊆ BC a subsystem, H_BC ≅ H_F ⊗ H_G with BC = FG → any bijection e : b × c ≃ f × g; reason: every subsystem factorization is such a bijection; the proof uses only that Q^α acts on AD
--   - generalization: Q^α as in Lemma 5.4 → the projectors for any thresholds h; reason: neither inequality uses the threshold conditions
--   - generalization: a pure state → any vector; reason: as in Lemma 5.4
--   - encoding: supp ρ ⊆ supp σ assumed throughout (footnote 14) → an explicit hypothesis SuppLE; reason: the standing assumption of footnote 14 written as a binder
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Remark 5.7, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Remark 5.7 (Operator inequalities), p. 25: "Let ρ_ABCD =
|Ψ_ABCD⟩⟨Ψ_ABCD|, Q^α_AD, and ρ^α_ABCD = |Ψ^α_ABCD⟩⟨Ψ^α_ABCD| be defined as in Lemma 5.4. Let
id_supp(ρ) denote the projector onto the support of the operator ρ. Then id_supp(ρ^α_{ADF}) ≤ Q^α_AD ≤
id_supp(ρ_AD) for any subsystem F ⊆ BC. (By that, we mean that H_BC is the product
H_BC ≅ H_F ⊗ H_G of two systems F and G, such that BC = FG.)" Footnote 18: the first inequality
abbreviates id_supp(ρ^α_{ADF}) ≤ Q^α_AD ⊗ id_F.
A factorization `BC = FG` is a bijection `e : b × c ≃ f × g` of the product basis.
-/

namespace SampMinEnt

/-- Remark 5.7 for any factorization `e : B ⊗ C ≅ F ⊗ G` and any thresholds. -/
theorem remark_5_7 {a b c d f g : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype f] [DecidableEq f]
    [Fintype g] [DecidableEq g] (Ψ : (a × (b × c)) × d → ℂ) (σ : Matrix c c ℂ)
    (hσ : σ.PosSemidef) (hsupp : SuppLE (ptraceLeft (ptraceLeft (stateABC Ψ))) σ) (m : ℕ)
    (h : ℕ → ℝ) (e : b × c ≃ f × g) (i : Fin m) :
    let φ := splitVec Ψ σ m h i
    -- `ρ^α_{ADF}`, an operator on `(A ⊗ D) ⊗ F`
    let ρADF : Matrix ((a × d) × f) ((a × d) × f) ℂ := Matrix.of fun p q =>
      ∑ v : g, φ ((p.1.1, e.symm (p.2, v)), p.1.2) * star (φ ((q.1.1, e.symm (q.2, v)), q.1.2))
    -- `ρ_AD`
    let ρAD : Matrix (a × d) (a × d) ℂ := Matrix.of fun p q =>
      ∑ y : b, ∑ z : c, Ψ ((p.1, (y, z)), p.2) * star (Ψ ((q.1, (y, z)), q.2))
    LoewnerLE (suppProj ρADF)
        (Matrix.kroneckerMap (· * ·) (splitQ Ψ σ m h i) (1 : Matrix f f ℂ)) ∧
      LoewnerLE (splitQ Ψ σ m h i) (suppProj ρAD) := by sorry

end SampMinEnt
