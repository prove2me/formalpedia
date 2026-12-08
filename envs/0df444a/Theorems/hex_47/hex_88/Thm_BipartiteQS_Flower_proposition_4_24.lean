-- Prove2me | Theorems.hex_47.hex_88.Thm_BipartiteQS_Flower_proposition_4_24
-- name    : BipartiteQS.Flower.proposition_4_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:12:09.407639+00:00
-- url     : https://prove2.me/theorems/47881415-04cb-5605-96e4-3c43f7af326f
-- title:
--   Proposition 4.24 — E_sq of flower states is 1 + ½ log d, of ρ^{ABB′} is 0; E_sq is lockable (fails Non Lock)
-- statement:
--   For every finite abelian group $G$, $d=|G|$, and every Fourier transform $U$ of $G$, the flower state $\rho^{AA'BB'}$ defined via its purification
--   $$|\Psi\rangle^{AA'BB'C}=\frac1{\sqrt{2d}}\sum_{i\in G,\ j\in\{0,1\}}|i\rangle^A|j\rangle^{A'}|i\rangle^B|j\rangle^{B'}U_j|i\rangle^C,\qquad U_0=\mathbb 1,\ U_1=U\quad(4.7)$$
--   satisfies $E_{sq}(\rho^{AA'BB'})=1+\tfrac12\log d$ (cut $AA'|BB'$) and $E_{sq}(\rho^{ABB'})=0$ (cut $A|BB'$, after discarding $A'$). Consequently squashed entanglement does not have property Non Lock of Table 3.2: there is no $c\ge0$ with $E_{sq}(\rho^{AA'B})\le E_{sq}(\rho^{AB})+c\log\operatorname{Rank}\rho^{A'}$ for all states $\rho^{AA'B}$.
--
--   Differences from the source:
--   - generalization: U the Fourier transform of Z_d, or more generally of a finite Abelian group labelling the ensemble E_0 (e.g. H^⊗ℓ for Z_2^ℓ) → IsFourierTransform U: U h g = χ_g(h)/√|G| for some bijection g ↦ χ_g of a finite abelian group G (|G| = d) onto its characters, not required to be a group isomorphism; reason: specializes to the discrete Fourier transform of Z_d (χ_g(h) = e^{2πigh/d}) and to H^⊗ℓ (χ_g(h) = (−1)^{g·h}); any such U is the Fourier transform with its columns relabelled, which leaves the set of states of E_1 unchanged, so the quantities in the statement (functions of that set, or of the flower state up to the local controlled relabelling on AA′ and BB′) are the same
--   - encoding: E_sq of Definition 4.1 (inf of ½I(A;B|E) over all extensions, E of unbounded dimension) → published Dependency50.P19.squashed (real sInf over extensions on (A×B)×Fin e, e ≥ 1); reason: every finite-dimensional E is ℂ^e; for density inputs the set is nonempty and bounded below by 0, so the sInf is the infimum; same values
--   - encoding: flower state ρ^{AA′BB′} via its purification (4.7) and ρ^{ABB′} → flowerState U = Tr_C |Ψ⟩⟨Ψ| on ((G×Fin 2)×(G×Fin 2)) and flowerReduced U = Tr_{A′} of it on G×(G×Fin 2); reason: literal; the A′, B′ qubits are Fin 2 and A, B, C are ℂ^G
--   - encoding: "This shows that squashed entanglement can be locked, i.e. does not possess property Non Lock (see table 3.2)" → the clause ¬ SquashedNonLock, with Non Lock as in Table 3.2 quantified over all states ρ^{AA′B} on finite types A, A′, B and Rank ρ^{A′} the matrix rank; reason: the printed conclusion, stated as a clause; it follows from the two values since Rank ρ^{A′} = 2 for the flower state
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 4.24, p. 146

import Mathlib
import Definitions.hex_0f.hex_e4.Def_BipartiteQS_Flower_IsFourierTransform
import Definitions.hex_d5.hex_d4.Def_BipartiteQS_Flower_FlowerState

noncomputable section

namespace BipartiteQS.Flower

open QAlgorithms.Papers.Independent.Dependency50.P19 (squashed)

/-- Proposition 4.24, Christandl 2006, arXiv:quant-ph/0604183v1, p. 146: for the flower states
(4.7) with `U_1` a Fourier transform of a finite abelian group `G` (`d = |G|`),
`E_sq(ρ^{AA'BB'}) = 1 + ½ log d` and `E_sq(ρ^{ABB'}) = 0`; hence squashed entanglement does not
have property Non Lock (Table 3.2). -/
theorem proposition_4_24 :
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (U : Matrix G G ℂ),
      IsFourierTransform U →
        squashed (flowerState U) = 1 + (1 / 2 : ℝ) * Real.logb 2 (Fintype.card G) ∧
        squashed (flowerReduced U) = 0) ∧
    ¬ SquashedNonLock := by sorry

end BipartiteQS.Flower
