-- Prove2me | Theorems.hex_12.hex_45.Thm_AntisymEnt_lemma_17
-- name    : AntisymEnt.lemma_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:12.432597+00:00
-- url     : https://prove2.me/theorems/1245a4cb-7f65-556a-9943-99a070edb7f2
-- title:
--   Lemma 17 (corrected: constant of $Q$ is $\frac{4d}{d-2}$) — $\wedge^2\otimes(\wedge^2)^*$ of $SU(d)$ splits into trivial, adjoint and $(2,2,1^{d-4})$ with projections $\Psi$, $Q$, $\mathbb P$
-- statement:
--   Let $d\ge3$. Under $SU(d)$ acting by $g\otimes g\otimes\bar g\otimes\bar g$ on $\wedge^2\mathbb C^d\otimes\wedge^2\mathbb C^d\subset(\mathbb C^d)^{\otimes4}$ (the representation $\wedge^2\otimes(\wedge^2)^*$), the space splits into three multiplicity-free irreducible components, the trivial representation, the adjoint representation $(2,1^{d-2})$ and $(2,2,1^{d-4})$, of dimensions $1$, $d^2-1$ and $\big(\frac{d(d-1)}2\big)^2-d^2$ (the last is $0$ for $d=3$). Their projections are
--   $$\Psi=\tfrac{2d}{d-1}(P_\wedge\otimes P_\wedge)(\Phi_{AA'}\otimes\Phi_{BB'})(P_\wedge\otimes P_\wedge)=|\Psi\rangle\langle\Psi|,\quad|\Psi\rangle=\tbinom d2^{-1/2}\sum_{i<j}|\psi_{ij}\rangle|\psi_{ij}\rangle,$$
--   $$Q=\tfrac{4d}{d-2}(P_\wedge\otimes P_\wedge)\big((1-\Phi)_{AA'}\otimes\Phi_{BB'}\big)(P_\wedge\otimes P_\wedge),\qquad\mathbb P=P_\wedge\otimes P_\wedge-Q-\Psi .$$
--   In Lean: $\Psi=|\Psi\rangle\langle\Psi|$ with $|\Psi\rangle$ a unit vector; $Q$ and $\mathbb P$ are orthogonal projections of ranks $d^2-1$ and $(d(d-1)/2)^2-d^2$; the three are pairwise orthogonal; $SU(d)$ fixes $\operatorname{ran}\Psi$ pointwise; $\operatorname{ran}Q$ is irreducible and isomorphic to $V_{(2,1^{d-2})}$ (under $g^{\otimes d}$); $\operatorname{ran}\mathbb P$ is invariant, $\mathbb P=0$ for $d=3$, and for $d\ge4$ $\operatorname{ran}\mathbb P$ is irreducible and isomorphic to $V_{(2,2,1^{d-4})}$.
--
--   Differences from the source:
--   - correction: Q = (2d/(d−2)) (P_∧⊗P_∧)((1−Φ)_{AA′}⊗Φ_{BB′})(P_∧⊗P_∧), claimed to be the projection → Q = (4d/(d−2)) (P_∧⊗P_∧)((1−Φ)_{AA′}⊗Φ_{BB′})(P_∧⊗P_∧); reason: the printed operator has eigenvalues {0, ½} with ½ of multiplicity d² − 1 and trace (d²−1)/2 (numerical check, d = 3, 4, 5, 6), so it is half of the rank-(d²−1) projection; the proof checks orthogonality and trace but not idempotence. With the printed Q, ℙ = P_∧⊗P_∧ − Q − Ψ is not a projection either; with 4d/(d−2) both are, with the printed ranks (counterexample to the printed claim: d = 4, Q² ≠ Q)
--   - reading: irreducible components named by Young diagrams with d, d−1, d−2 rows (page image) → the trivial representation (pointwise fixed), V_(2,1^{d−2}) and V_(2,2,1^{d−4}) as Young-symmetriser images under g^{⊗d}, restricted to SU(d); reason: for SU(d) the diagram (2,1^{d−2}) is the adjoint representation and full columns are trivial, as the paper explains on p. 21
--   - reading: Lemma 17 states no range for d → d ≥ 3; for d = 3 the third component is 0; reason: Q has the factor 1/(d−2) and ∧²ℂ^d ⊗ its dual is one-dimensional for d = 2; for d = 3 the printed dimension (d(d−1)/2)² − d² is 0
--   - encoding: the representation ∧² ⊗ (∧²)* (dual of the second factor) → SU(d) acting by g ⊗ g ⊗ ḡ ⊗ ḡ on ∧²ℂ^d ⊗ ∧²ℂ^d ⊂ (ℂ^d)^{⊗4}; reason: the dual of a unitary representation is its complex conjugate, realised on the same space; this is the symmetry of the partial transposes ρ^Γ_y (p. 10, p. 21)
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 17, p. 21

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 17** (arXiv:0910.4151v5, p. 21; corrected constant in `Q`). Let `d ≥ 3`. On
`∧²ℂ^d ⊗ ∧²ℂ^d ⊂ (ℂ^d)^{⊗4}` (factors `A B A' B'`), with `SU(d)` acting by `g ⊗ g ⊗ ḡ ⊗ ḡ`:
(a) `Ψ = (2d/(d−1))(P_∧⊗P_∧)(Φ_{AA'}⊗Φ_{BB'})(P_∧⊗P_∧) = |Ψ⟩⟨Ψ|` with the unit vector
`|Ψ⟩ = C(d,2)^{-1/2} Σ_{i<j} |ψ_ij⟩|ψ_ij⟩`; (b) `Q = (4d/(d−2))(P_∧⊗P_∧)((1−Φ)_{AA'}⊗Φ_{BB'})(P_∧⊗P_∧)`
is an orthogonal projection of rank `d² − 1`; (c) `ℙ = P_∧⊗P_∧ − Q − Ψ` is an orthogonal
projection of rank `(d(d−1)/2)² − d²`, and `Ψ, Q, ℙ` are pairwise orthogonal; (d) `SU(d)` fixes
`ran Ψ` pointwise (the trivial representation), `ran Q` is irreducible and isomorphic to the
adjoint representation `V_(2,1^{d−2})`, `ran ℙ` is invariant, `ℙ = 0` for `d = 3`, and for `d ≥ 4`
`ran ℙ` is irreducible and isomorphic to `V_(2,2,1^{d−4})`. -/
theorem lemma_17 (d : ℕ) (hd : 3 ≤ d) :
    psiProj d = pureOp (psiVec d) ∧ IsUnit' (psiVec d) ∧
    (qProj d).IsHermitian ∧ qProj d * qProj d = qProj d ∧
      ((qProj d).rank : ℚ) = (d : ℚ) ^ 2 - 1 ∧
    (pProj d).IsHermitian ∧ pProj d * pProj d = pProj d ∧
      ((pProj d).rank : ℚ) = ((d : ℚ) * ((d : ℚ) - 1) / 2) ^ 2 - (d : ℚ) ^ 2 ∧
    psiProj d * qProj d = 0 ∧ psiProj d * pProj d = 0 ∧ qProj d * pProj d = 0 ∧
    (∀ g ∈ SUGroup d, ∀ v ∈ ran (psiProj d), mixedAction d g *ᵥ v = v) ∧
    IsIrreducible (SUGroup d) (mixedAction d) (ran (qProj d)) ∧
    RepIso (SUGroup d) (mixedAction d) (ran (qProj d))
      (tensorAction (shapeAdjoint d).sum d) (youngSpace (shapeAdjoint d) d) ∧
    IsInvariant (SUGroup d) (mixedAction d) (ran (pProj d)) ∧
    (d = 3 → pProj d = 0) ∧
    (4 ≤ d → IsIrreducible (SUGroup d) (mixedAction d) (ran (pProj d)) ∧
      RepIso (SUGroup d) (mixedAction d) (ran (pProj d))
        (tensorAction (shapeTwoTwo d).sum d) (youngSpace (shapeTwoTwo d) d)) := by sorry

end AntisymEnt
