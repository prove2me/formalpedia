-- Prove2me | Theorems.hex_16.hex_b3.Thm_CovariantLearning_proposition_24
-- name    : CovariantLearning.proposition_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:03:28.088499+00:00
-- url     : https://prove2.me/theorems/16b3915c-0275-5f3a-acb8-289aedb42c06
-- title:
--   Proposition 24 — circuit for the generalized Schur transform U_Sch^{(Wr_n)} (fixed γ_α of Eq. (75)) with n N^{(G)}_Sch(ε/2n) + O(n(b_Λ+b_R+m_max⁴)polylog) gates
-- statement:
--   **Proposition 24** (coherent wreath-product Schur transform), arXiv:2609.39280v1, p. 59. There are universal `C, c > 0` such that for every compact `G`, continuous unitary representation `U` on `H = ℂ^{d_H}` with an isotypic decomposition (local irreps `U_λ` in fixed bases), injective encodings of the irrep labels (`b_Λ` qubits; labels ordered by the numerical value of their codes) and of the irrep basis vectors (`b_R` qubits), `n ≥ 1` and `0 < ε < 1`, the generalized Schur transform `U^{(Wr_n)}_Sch` — a unitary realizing `R(w) ≅ ⊕_α γ_α(w) ⊗ 1_{U_α}` with the fixed induced matrices `γ_α` of Eq. (75), Young's orthogonal form on the little-group factors — admits a circuit of one- and two-qubit gates with operator-norm error at most `ε`, from the computational-basis input to the output registers `|α⟩, ℂ[P_n], R_n, S_α, U_α` of Eq. (338), with gate count at most `n N^{(G)}_Sch(ε/(2n)) + C n (b_Λ + b_R + m_max⁴)(log(n + m_max + ε⁻¹ + 2))^c`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - reading: "the Young orthogonal matrix conventions used for the symmetric-group irreps in Ref. [BGO26]" (p. 8) → the classical Young orthogonal form on standard tableaux (stored as Yamanouchi words): s_j v_T = r⁻¹ v_T + √(1 − r⁻²) v_{s_j T}, r = c(j+1) − c(j), content c = column − row; youngOrth is the unique homomorphism with these generators; reason: [BGO26] is not reproduced in the paper; this is the standard convention of the textbooks cited on p. 8 [Ful97, CSST10] and the one in which the one-row diagram (n) is the trivial irrep, consistent with the labelling (16); a different sign or ordering convention only relabels the same orthonormal tableau basis
--   - reading: "a unitary realizing Eqs. (56) and (57), with the fixed induced matrices γ_α of Eq. (75)" (p. 14) → some unitary Usch with Usch R(w) Usch† = ⊕_α γ_α(w) ⊗ 1_{u_α} for the γ_α of Eq. (75) (gammaInd: |p⟩ ↦ |q⟩, U_n(q·g) P_{R_n}(η) ⊗ g_α(η), q = p_{σ·(p⁻¹·λ↑(n))}, η = qσp⁻¹), with existential multiplicity dimensions u_α; the action (56) of V^{⊗n} on U_α is not imposed; reason: for fixed irreducible pairwise inequivalent γ_α, Eq. (57) determines U_Sch up to a unitary on each multiplicity space U_α, and the paper fixes no basis of U_α in this definition; the existential covers exactly that freedom
--   - encoding: the sets P_n, λ↑(n), H_n and the block components η_λ (Eqs. (50)-(52), (58)-(60)) → λ↑(n) by its block property Σ_{l'≺l} n_{l'} ≤ i < Σ_{l'⪯l} n_{l'}; P_n as a subtype of S_n; η_λ as the permutation of Fin n_λ induced on the λ-block; p_λ via Mathlib's stable Tuple.sort; tensor factors of P_{R_n}(η) compared by heterogeneous equality; reason: definitions as printed; Tuple.eq_sort_iff is exactly condition (49) for p⁻¹; the junk branches of the definitions are never reached for η = qσp⁻¹ ∈ H_n
--   - reading: "We fix a total order µ1 ≺ · · · ≺ µ|ΛU| on ΛU" (p. 12) → labels ordered by the numerical value Σ_j encL(l)_j 2^j of their codes; reason: the circuit of Fig. 6 stably sorts the encoded label registers, so the order is the one its comparator computes; the paper allows any fixed order
--   - encoding: register layout of Fig. 6 / Eq. (338) and the parameters b_Λ, b_R → input: n binary registers of ⌈log₂ d_H⌉ qubits; output, in order: |α⟩ (row lengths of α^λ for the labels in ord order, ⌈log₂(n+1)⌉ bits each), ℂ[P_n] (p(0),…,p(n−1), ⌈log₂ n⌉ bits each), R_n (encR site by site, b_R bits each), S_α (Yamanouchi words, ⌈log₂ m_λ⌉ bits per letter, padded to n⌈log₂ m_λ⌉ per label), U_α (an existential injective encoding), then |0⟩ ancillas; labels and irrep basis vectors by the given injective encodings of widths b_Λ, b_R (also used by N^{(G)}_Sch); reason: the paper fixes no bit layout; b_Λ, b_R are defined by these encodings; the free U_α encoding is absorbed by the multiplicity freedom of the generalized Schur transform
-- source:
--   arXiv:2609.39280v1, Proposition 24, p. 59

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_34.hex_c5.Def_CovariantLearning_Wreath
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix
import Definitions.hex_bf.hex_94.Def_CovariantLearning_YoungOrth

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Proposition 24** (coherent wreath-product Schur transform), arXiv:2609.39280v1, p. 59. There
are universal `C, c > 0` such that for every compact `G`, continuous unitary representation `U` on
`H = ℂ^{d_H}` with an isotypic decomposition (local irreps `irr` in fixed bases), injective encodings
of the irrep labels (`b_Λ` qubits; labels are ordered by the numerical value of their codes) and of
the irrep basis vectors (`b_R` qubits), `n ≥ 1` and `0 < ε < 1`, the generalized Schur transform
`U^{(Wr_n)}_Sch` — a unitary realizing `R(w) ≅ ⊕_α γ_α(w) ⊗ 1_{U_α}` with the fixed induced matrices
`γ_α` of Eq. (75) (Young's orthogonal form on the little-group factors) — admits a circuit of one-
and two-qubit gates with operator-norm error at most `ε` from the computational-basis input to the
output registers `|α⟩, ℂ[P_n], R_n, S_α, U_α` of Eq. (338), with gate count at most
`n N^{(G)}_Sch(ε/(2n)) + C n (b_Λ + b_R + m_max⁴)(log(n + m_max + ε⁻¹ + 2))^c`. -/
theorem proposition_24 :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      {dH : ℕ} (U : G →* UMat (Fin dH)), Continuous (fun g => rm U g) →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim mult : Λ → ℕ)
        (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ) (T : Matrix (IsoIdx Λ dim mult) (Fin dH) ℂ),
      IsIsoDecomp (rm U) Λ dim mult irr T →
      ∀ {bL bR : ℕ} (encL : Λ → (Fin bL → Fin 2)) (encR : ∀ l, Fin (dim l) → (Fin bR → Fin 2)),
      Function.Injective encL → (∀ l, Function.Injective (encR l)) →
      ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      let ord : Λ → ℕ := fun l => ∑ j : Fin bL, ((encL l j : Fin 2) : ℕ) * 2 ^ (j : ℕ)
      ∃ (u : MultiPart mult n → ℕ)
        (Usch : Matrix (Σ α : MultiPart mult n, GIdx (fun l => Fin (dim l)) ord α × Fin (u α))
          (Fin n → Fin dH) ℂ),
        IsAdaptedSchurDep (wrRep (rm U) n) (fun α => gammaInd irr ord α) u Usch ∧
        ∃ (bU N : ℕ) (encU : ∀ α, Fin (u α) → (Fin bU → Fin 2)) (circ : List (GateApp (Fin N))),
          (∀ α, Function.Injective (encU α)) ∧ OverGates allGates circ ∧
          opNorm (circU circ *
              encMat (fun x : Fin n → Fin dH => blocksCfg N (List.ofFn fun i => bitsList (binEnc dH (x i)))) -
            encMat (schurOutCfg N ord (fun l y => bitsList (encR l y)) encU) * Usch) ≤ ε ∧
          (circ.length : ENNReal) ≤
            (n : ENNReal) * (NSch allGates dim mult T encL encR (ε / (2 * n)) : ENNReal) +
              ENNReal.ofReal (C * n * (bL + bR + ((Finset.univ.sup mult : ℕ) : ℝ) ^ 4) *
                Real.log (n + (Finset.univ.sup mult : ℕ) + 1 / ε + 2) ^ c) := by sorry

end CovariantLearning
