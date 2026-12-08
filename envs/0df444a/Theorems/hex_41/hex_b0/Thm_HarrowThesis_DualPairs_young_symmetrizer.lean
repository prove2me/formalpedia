-- Prove2me | Theorems.hex_41.hex_b0.Thm_HarrowThesis_DualPairs_young_symmetrizer
-- name    : HarrowThesis.DualPairs.young_symmetrizer
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:15.230934+00:00
-- url     : https://prove2.me/theorems/41b0e35a-3f71-5ee0-b9d4-a10cc3bad63a
-- title:
--   Young symmetrizer claim (corrected: oblique rank-one block |y(T)⟩⟨ỹ(T)|, ⟨ỹ(T)|y(T)⟩ = 1) — Π_{λ:T} is idempotent with support ≅ Q^d_λ
-- statement:
--   Let $\lambda\in\mathcal I_{d,n}$ and let $T$ be a Young tableau of shape $\lambda$. The Young symmetrizer $\Pi_{\lambda:T}$ of (5.23) is a projection ($\Pi_{\lambda:T}^2=\Pi_{\lambda:T}$) whose support is a subspace isomorphic to $\mathcal Q^d_\lambda$ (as a representation of $\mathcal U_d$). In particular, for every Schur transform $U_{\rm Sch}$,
--   $$U_{\rm Sch}\Pi_{\lambda:T}U_{\rm Sch}^\dagger=|\lambda\rangle\langle\lambda|\otimes I_{\mathcal Q^d_\lambda}\otimes|y(T)\rangle\langle\tilde y(T)|$$
--   for some unit vector $|y(T)\rangle\in\mathcal P_\lambda$ and some $|\tilde y(T)\rangle\in\mathcal P_\lambda$ with $\langle\tilde y(T)|y(T)\rangle=1$.
--
--   Differences from the source:
--   - correction: $U_{\rm Sch}\Pi_{\lambda:T}U_{\rm Sch}^\dagger=|\lambda\rangle\langle\lambda|\otimes|y(T)\rangle\langle y(T)|\otimes I_{\mathcal Q^d_\lambda}$, a Hermitian projector → $|y(T)\rangle\langle\tilde y(T)|$ with $\langle\tilde y(T)|y(T)\rangle=1$, and "projection" read as idempotent; reason: with the normalisation $\dim\mathcal P_\lambda/n!$ of (5.23), $\Pi_{\lambda:T}$ is idempotent but not self-adjoint: for $n=3$, $T$ = rows $(1\,2)$, $(3)$, $d=2$ (and $d=3$), $\Pi^2=\Pi$ and $\mathrm{rank}\,\Pi=\dim\mathcal Q^d_\lambda$ ($2$, resp. $8$) but $\Pi\ne\Pi^\dagger$ (because $P(r)^\dagger=P(r^{-1})$, $\Pi^\dagger$ has the row and column sums in the other order, and they do not commute), whereas the printed right-hand side is Hermitian and $U_{\rm Sch}$ is unitary. The corrected form is the image of a rank-one idempotent of $\mathcal P_\lambda$; no case of the source's domain is excluded.
--   - encoding: the factor order $|\lambda\rangle\langle\lambda|\otimes(\mathcal P_\lambda\text{ part})\otimes I_{\mathcal Q^d_\lambda}$ → $\bigoplus_\mu I_{\mathcal Q^d_\mu}\otimes Y_\mu$ with $Y_\mu=0$ for $\mu\ne\lambda$ and $Y_\lambda=|y\rangle\langle\tilde y|$, in the $\mathcal Q\otimes\mathcal P$ order of (5.16)/(5.18); $U_{\rm Sch}$ → every unitary satisfying (5.18) in the fixed bases; reason: the thesis uses both factor orders on pp. 120 and 123; the vector $y(T)$ may depend on the chosen $U_{\rm Sch}$, as the bases of $\mathcal P_\lambda$ are arbitrary (p. 121).
--   - encoding: "support isomorphic to $\mathcal Q^d_\lambda$" → a linear isomorphism from the range of $\Pi_{\lambda:T}$ onto the Schur module carrying $U^{\otimes n}$ to $q^d_\lambda(U)$ for every $U\in\mathcal U_d$; reason: the isomorphism is of $\mathcal U_d$-representations, as $\mathcal Q^d_\lambda$ is a $\mathcal U_d$-irrep.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Young symmetrizer claim (unnumbered, §5.3.1, PDF 123), Eq. (5.23), p. 123

import Mathlib
import Definitions.hex_ee.hex_6b.Def_HarrowThesis_DualPairs_SchurData

open scoped Matrix

namespace HarrowThesis.DualPairs

open QAlgorithms QAlgorithms.Schur

attribute [local instance] Classical.propDecidable

/-- **Young symmetrizer claim** (Harrow, arXiv:quant-ph/0512255v1, §5.3.1, p. 123), corrected.
Let `λ ∈ I_{d,n}` and `T` a Young tableau of shape `λ`. Then
(a) `Π_{λ:T}` is a projection (idempotent): `Π_{λ:T}² = Π_{λ:T}`;
(b) its support (range) is a subspace isomorphic to `Q^d_λ` as a representation of `U_d`, the
isomorphism carrying `q^d_λ(U)` to the action of `U^{⊗n}`;
(c) for every Schur transform `U_Sch`, `U_Sch Π_{λ:T} U_Sch† = |λ⟩⟨λ| ⊗ I_{Q^d_λ} ⊗ |y(T)⟩⟨ỹ(T)|`
for some unit vector `|y(T)⟩ ∈ P_λ` and some `|ỹ(T)⟩ ∈ P_λ` with `⟨ỹ(T)|y(T)⟩ = 1`
(the printed form has `⟨y(T)|` in place of `⟨ỹ(T)|`, which would make `Π_{λ:T}` self-adjoint). -/
theorem young_symmetrizer {d n : ℕ} (la : Partition d n) (T : la.val.cells ≃ Fin n)
    (hT : IsYoungTableau la.val T) :
    youngSymmetrizer la T * youngSymmetrizer la T = youngSymmetrizer la T ∧
    (∃ e : LinearMap.range (Matrix.toEuclideanLin (youngSymmetrizer la T)) ≃ₗ[ℂ] schurModule la,
      ∀ W ∈ Matrix.unitaryGroup (Fin d) ℂ, ∀ x : schurModule la,
        ((e.symm (polynomialRepresentation la W x) : EuclideanSpace ℂ (Fin n → Fin d))) =
          Matrix.toEuclideanLin (piKron n W) (e.symm x : EuclideanSpace ℂ (Fin n → Fin d))) ∧
    ∀ U : Matrix (SchurIdx d n) (Fin n → Fin d) ℂ, IsSchurTransform d n U →
      ∃ Y : (mu : Partition d n) → Matrix (Fin (dimP mu)) (Fin (dimP mu)) ℂ,
        (∀ mu, mu ≠ la → Y mu = 0) ∧
        (∃ y yt : Fin (dimP la) → ℂ, star y ⬝ᵥ y = 1 ∧ star yt ⬝ᵥ y = 1 ∧
          Y la = Matrix.vecMulVec y (star yt)) ∧
        U * youngSymmetrizer la T * Uᴴ =
          Matrix.blockDiagonal' fun mu : Partition d n =>
            Matrix.kronecker (1 : Matrix (Fin (dimQ mu)) (Fin (dimQ mu)) ℂ) (Y mu) := by sorry

end HarrowThesis.DualPairs
