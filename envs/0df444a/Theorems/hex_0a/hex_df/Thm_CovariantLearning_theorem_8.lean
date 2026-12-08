-- Prove2me | Theorems.hex_0a.hex_df.Thm_CovariantLearning_theorem_8
-- name    : CovariantLearning.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:05.086767+00:00
-- url     : https://prove2.me/theorems/0adf4efe-d62f-5cff-aa51-8b9e4d8dd4ac
-- title:
--   Theorem 8 — high-probability learning of covariant isometries: diamond n = O((D′_G + K_G log η⁻¹)/ε²), Choi n = O((C′_G + log η⁻¹)/ε²), with the gate bound (130)
-- statement:
--   **Theorem 8** (learning covariant isometries in diamond and Choi trace distance with high probability), arXiv:2609.39280v1, p. 25. For every fixed finite universal gate set `gs` there are constants `C, c > 0` such that for every compact `G`, continuous unitary representations `U₁` on `I = ℂ^{d₁}`, `U₂` on `O = ℂ^{d₂}` with isotypic decompositions (multiplicities `m_λ`, `M_λ`), `W_G ≠ ∅`, label and irrep-basis encodings, `0 < η ≤ 1/2` and `0 < ε ≤ 1`: (diamond) some parallel protocol with `n ≤ C (D′_G + K_G log η⁻¹)/ε²` queries outputs isometries `Ŵ` with `Prob[d_⋄(W, Ŵ) > ε] ≤ η` for every `W ∈ W_G`, and some parallel query circuit over `gs` with `n ≤ C (D′_G + K_G log η⁻¹)/ε²` queries and at most `C(n N^{(G↷I)}_Sch(η/(16n)) + n N^{(G↷O)}_Sch(η/(16n))) + C(D_G + n + log η⁻¹ + log ε⁻¹ + 2)^c` gates (classical post-processing included) achieves the same guarantee for its decoded output; (Choi) the same with `C′_G + log η⁻¹` and `d_tr(ρ_W, ρ_Ŵ) > ε`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - encoding: gate complexity with no computational model fixed → circuits of one- and two-qubit gates over any finite universal gate set gs (constants depend on gs), ⌈log₂ d⌉-qubit binary registers, clean ancillas, final computational-basis measurement, NAND post-processing counted, fixed-point outputs; reason: the paper fixes no model; the standard model changes only constants and polynomial factors
--   - encoding: n parallel queries to the unknown map in a circuit → each query acts on an encoded register and outputs |0⟩ outside the input code space; reason: a fixed CPTP extension; protocols query on code states, so it is never used by correct protocols
--   - encoding: outputs a (classical description of an) estimate → the circuit output is decoded from fixed-point bits as a matrix (Choi matrix or isometry in a fixed explicit layout); the guarantee is stated for the decoded matrix, which need not be exactly a channel/isometry; reason: finite-precision classical descriptions; the ideal clause separately requires exact channel/isometry outputs
--   - reading: the Haar measure on W_G and √(M_λ − m_λ) (implicitly W_G ≠ ∅) → hypothesis W_G ≠ ∅ (equivalently m_λ ≤ M_λ for all λ); reason: the paper's objects are only defined when W_G is nonempty; declared in BRIEF.json
--   - encoding: N^{(G↷X)}_Sch(ξ): gate count of the Schur transform on X with operator-norm error ξ → the least gate count (⊤ if none) of a circuit over gs mapping the binary-encoded input to the label/irrep/multiplicity registers (encodings of labels and irrep bases are parameters, multiplicity in binary) within operator-norm error ξ; reason: the paper leaves the register layout open
-- source:
--   arXiv:2609.39280v1, Theorem 8, p. 25

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 8** (learning covariant isometries in diamond and Choi trace distance with high
probability), arXiv:2609.39280v1, p. 25. For every fixed finite universal gate set `gs` there are
constants `C, c > 0` such that for every compact `G`, continuous unitary representations `U₁` on
`I = ℂ^{d₁}`, `U₂` on `O = ℂ^{d₂}` with isotypic decompositions (multiplicities `m_λ`, `M_λ`),
`W_G ≠ ∅`, label and irrep-basis encodings, `0 < η ≤ 1/2` and `0 < ε ≤ 1`:
(diamond) some parallel protocol with `n ≤ C (D′_G + K_G log η⁻¹)/ε²` queries outputs isometries `Ŵ`
with `Prob[d_⋄(W, Ŵ) > ε] ≤ η` for every `W ∈ W_G`, and some parallel query circuit over `gs` with
`n ≤ C (D′_G + K_G log η⁻¹)/ε²` queries and at most
`C(n N^{(G↷I)}_Sch(η/(16n)) + n N^{(G↷O)}_Sch(η/(16n))) + C(D_G + n + log η⁻¹ + log ε⁻¹ + 2)^c`
gates (classical post-processing included) achieves the same guarantee for its decoded output;
(Choi) the same with `C′_G + log η⁻¹` and `d_tr(ρ_W, ρ_Ŵ) > ε`. -/
theorem theorem_8 (gs : Set Gate) (hgs : IsFiniteUniversal gs) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      {d₁ d₂ : ℕ} (U₁ : G →* UMat (Fin d₁)) (U₂ : G →* UMat (Fin d₂)),
      Continuous (fun g => rm U₁ g) → Continuous (fun g => rm U₂ g) →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim m M : Λ → ℕ)
        (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ)
        (T₁ : Matrix (IsoIdx Λ dim m) (Fin d₁) ℂ) (T₂ : Matrix (IsoIdx Λ dim M) (Fin d₂) ℂ),
      IsIsoDecomp (rm U₁) Λ dim m irr T₁ → IsIsoDecomp (rm U₂) Λ dim M irr T₂ →
      (covIso (rm U₁) (rm U₂)).Nonempty →
      ∀ {bL bR : ℕ} (encL : Λ → (Fin bL → Fin 2)) (encR : ∀ l, Fin (dim l) → (Fin bR → Fin 2)),
      Function.Injective encL → (∀ l, Function.Injective (encR l)) →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let b := max (Nat.clog 2 d₁) (Nat.clog 2 d₂)
      let encI : Fin d₁ → (Fin b → Fin 2) := fun x => binDigits b x
      let encO : Fin d₂ → (Fin b → Fin 2) := fun x => binDigits b x
      -- diamond distance, ideal protocol (estimates are isometries)
      ((∃ n : ℕ, (n : ℝ) ≤ C * (parD' m M + parK m * Real.log (1 / η)) / ε ^ 2 ∧
        ∃ (r : ℕ) (P : ParProtocol (Fin d₁) (Fin d₂) n r (Matrix (Fin d₂) (Fin d₁) ℂ)),
          ∀ W ∈ covIso (rm U₁) (rm U₂), P.law (conjMap W) {V | ¬ IsIsometry V} = 0 ∧
            P.law (conjMap W) {V | ε < dDiamondIso W V} ≤ ENNReal.ofReal η) ∧
      -- diamond distance, gate model
       (∃ n : ℕ, (n : ℝ) ≤ C * (parD' m M + parK m * Real.log (1 / η)) / ε ^ 2 ∧
        ∃ (a mb L : ℕ) (Q : ParQCircuit n a (Fin b) mb), Q.Over gs ∧
          (Q.gates : ENNReal) ≤ ENNReal.ofReal C *
              ((n : ENNReal) * (NSch gs dim m T₁ encL encR (η / (16 * n)) : ENNReal) +
                (n : ENNReal) * (NSch gs dim M T₂ encL encR (η / (16 * n)) : ENNReal)) +
            ENNReal.ofReal (C * (parD m M + n + Real.log (1 / η) + Real.log (1 / ε) + 2) ^ c) ∧
          ∀ W ∈ covIso (rm U₁) (rm U₂),
            Q.law (fun X => W * X * Wᴴ) encI encO (decodeMat L d₂ d₁) {V | ε < dDiamondIso W V} ≤
              ENNReal.ofReal η) ∧
      -- Choi trace distance, ideal protocol
       (∃ n : ℕ, (n : ℝ) ≤ C * (parC' dim m M + Real.log (1 / η)) / ε ^ 2 ∧
        ∃ (r : ℕ) (P : ParProtocol (Fin d₁) (Fin d₂) n r (Matrix (Fin d₂) (Fin d₁) ℂ)),
          ∀ W ∈ covIso (rm U₁) (rm U₂), P.law (conjMap W) {V | ¬ IsIsometry V} = 0 ∧
            P.law (conjMap W) {V | ε < choiDistIso W V} ≤ ENNReal.ofReal η) ∧
      -- Choi trace distance, gate model
       (∃ n : ℕ, (n : ℝ) ≤ C * (parC' dim m M + Real.log (1 / η)) / ε ^ 2 ∧
        ∃ (a mb L : ℕ) (Q : ParQCircuit n a (Fin b) mb), Q.Over gs ∧
          (Q.gates : ENNReal) ≤ ENNReal.ofReal C *
              ((n : ENNReal) * (NSch gs dim m T₁ encL encR (η / (16 * n)) : ENNReal) +
                (n : ENNReal) * (NSch gs dim M T₂ encL encR (η / (16 * n)) : ENNReal)) +
            ENNReal.ofReal (C * (parD m M + n + Real.log (1 / η) + Real.log (1 / ε) + 2) ^ c) ∧
          ∀ W ∈ covIso (rm U₁) (rm U₂),
            Q.law (fun X => W * X * Wᴴ) encI encO (decodeMat L d₂ d₁) {V | ε < choiDistIso W V} ≤
              ENNReal.ofReal η)) := by sorry

end CovariantLearning
