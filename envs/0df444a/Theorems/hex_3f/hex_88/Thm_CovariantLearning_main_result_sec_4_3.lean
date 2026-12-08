-- Prove2me | Theorems.hex_3f.hex_88.Thm_CovariantLearning_main_result_sec_4_3
-- name    : CovariantLearning.main_result_sec_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:33.906661+00:00
-- url     : https://prove2.me/theorems/3f88815e-76a4-5405-859b-62d7ea908d5c
-- title:
--   Main result (Sec. 4.3) — gate-efficient optimal learner of permutation-invariant states: n = ⌈(8(D_st−1)+32log(2/η))/ε²⌉ copies, O_d(poly(k,ε⁻¹,log η⁻¹)) gates
-- statement:
--   **Main result of Sec. 4.3** ("Implementation": gate-efficient learner of covariant states), arXiv:2609.39280v1, p. 23. (119) For every compact `G`, continuous unitary representation `U` with `D_st ≥ 2`, `0 < ε, η < 1` and `n` satisfying Eq. (113): if a preparation maps every `ρ^{⊗n}`, `ρ ∈ S_G(H)`, to a state within trace distance `δ_p` of the encoded purified ensemble, and a measurement on `(ℂ^{D_st})^{⊗n}` couples its unit-vector output `û` to the ideal Hayashi outcome with `Prob[‖û - u‖₂ > τ] ≤ ζ` (`ζ ≥ 0`) on every input supported on `Sym^n`, then the reconstruction `ρ̂_impl = Tr_E[J|û⟩⟨û|J†]` satisfies `Prob[d_tr(ρ, ρ̂_impl) > ε + τ] ≤ η + δ_p + ζ`. (Permutations) For every fixed finite universal gate set and `d ≥ 2` there are `C, c > 0` such that for `k ≥ 1`, `0 < ε, η < 1`, `D_st = binom(k + d² - 1, d² - 1)` and `n = ⌈(8(D_st - 1) + 32 log(2/η))/ε²⌉`, a circuit on `n` copies of `k` qudits with at most `C (k + ε⁻¹ + log η⁻¹ + 2)^c` gates (classical post-processing included) outputs an estimate with `Prob[d_tr(ρ, ρ̂) > ε] ≤ η` for every permutation-invariant `ρ`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - encoding: gate complexity with no computational model fixed → circuits of one- and two-qubit gates over any finite universal gate set gs (constants depend on gs), ⌈log₂ d⌉-qubit binary registers, clean ancillas, final computational-basis measurement, NAND post-processing counted, fixed-point outputs; reason: the paper fixes no model; the standard model changes only constants and polynomial factors
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - encoding: the estimate reported as multiplicity blocks ρ̂_λ → for permutations, the estimate is decoded from its coordinates in the orbit-sum basis of permutation-invariant operators on (ℂ^d)^{⊗k} (D_st coordinates, explicit index); reason: an explicit polynomial-size description; the blocks are related to these coordinates by a fixed linear map
--   - encoding: (119): purification and encoding prepare the ensemble within trace distance δ_p; Theorem 18 couples û to u → abstract hypotheses: a preparation map with outputs density operators within trace distance δ_p of the encoded ensemble ∫(J†ΨΨ†J)^{⊗n}, and a measurement with outcomes unit vectors coupled to the Hayashi outcome on every input on Sym^n; ρ̂_impl = Tr_E[J|û⟩⟨û|J†]; reason: the hypotheses of (119) made explicit
--   - encoding: (119) with ζ the failure probability of the coupling of Theorem 18 (0 < ζ < 1/2 there) → hypothesis 0 ≤ ζ; reason: probability bounds are written with ENNReal.ofReal, which truncates a negative ζ to 0; without 0 ≤ ζ the clause would be false (exact coupling, δ_p = 0, ζ = −η); a probability cannot be at most a negative number, so no source case is excluded
--   - reading: k qudits for the permutation learner → k ≥ 1; reason: the permutation-covariant results of the paper (Theorems 10, 12, Prop. 31, PCovChan_{k,d}) take k ≥ 1
-- source:
--   arXiv:2609.39280v1, Main result (Sec. 4.3 'Implementation', gate-efficient permutation-invariant state learner), p. 23

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_98.hex_bf.Def_CovariantLearning_Appendix

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Main result of Sec. 4.3** ("Implementation": gate-efficient learner of covariant states),
arXiv:2609.39280v1, p. 23. (119) For every compact `G`, continuous unitary representation `U` with
`D_st ≥ 2`, `0 < ε, η < 1` and `n` satisfying Eq. (113): if a preparation maps every `ρ^{⊗n}`,
`ρ ∈ S_G(H)`, to a state within trace distance `δ_p` of the encoded purified ensemble, and a
measurement on `(ℂ^{D_st})^{⊗n}` couples its unit-vector output `û` to the ideal Hayashi outcome with
`Prob[‖û - u‖₂ > τ] ≤ ζ` (`ζ ≥ 0`) on every input supported on `Sym^n`, then the reconstruction
`ρ̂_impl = Tr_E[J|û⟩⟨û|J†]` satisfies `Prob[d_tr(ρ, ρ̂_impl) > ε + τ] ≤ η + δ_p + ζ`.
(Permutations) For every fixed finite universal gate set and `d ≥ 2` there are `C, c > 0` such that
for `k ≥ 1`, `0 < ε, η < 1`, `D_st = binom(k + d² - 1, d² - 1)` and
`n = ⌈(8(D_st - 1) + 32 log(2/η))/ε²⌉`, a circuit on `n` copies of `k` qudits with at most
`C (k + ε⁻¹ + log η⁻¹ + 2)^c` gates (classical post-processing included) outputs an estimate with
`Prob[d_tr(ρ, ρ̂) > ε] ≤ η` for every permutation-invariant `ρ`. -/
theorem main_result_sec_4_3 :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      {ι : Type} [Fintype ι] [DecidableEq ι] (U : G →* UMat ι), Continuous (fun g => rm U g) →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim mult : Λ → ℕ)
        (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ) (T : Matrix (IsoIdx Λ dim mult) ι ℂ),
      IsIsoDecomp (rm U) Λ dim mult irr T → 2 ≤ Dst (rm U) →
      ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 → ∀ n : ℕ,
      ⌈(2 * ((Dst (rm U) : ℝ) - 1) + 8 * Real.log (1 / η)) / ε ^ 2⌉ ≤ (n : ℤ) →
      ∀ (τ ζ δp : ℝ), 0 ≤ ζ → ∀
        (Prep : Matrix (Fin n → ι) (Fin n → ι) ℂ →
          Matrix (Fin n → KIdx Λ mult) (Fin n → KIdx Λ mult) ℂ)
        (Mimpl : Meas (Fin n → KIdx Λ mult) (KIdx Λ mult → ℂ)),
      (∀ ρ ∈ invStates (rm U), IsDensity (Prep (tpow n ρ)) ∧
        trDist (Prep (tpow n ρ)) (encodedEnsemble (rm U) dim mult T n ρ) ≤ δp) →
      (∀ σ : Matrix (Fin n → KIdx Λ mult) (Fin n → KIdx Λ mult) ℂ, IsDensity σ →
        SupportedOn (symSubspace n (KIdx Λ mult)) σ →
        ∃ π : MeasureTheory.Measure ((KIdx Λ mult → ℂ) × (KIdx Λ mult → ℂ)),
          π.map Prod.fst = Mimpl.law σ ∧ π.map Prod.snd = hayashiLaw n σ ∧
          π {p | τ < vnorm (p.1 - p.2)} ≤ ENNReal.ofReal ζ) →
      ∀ ρ ∈ invStates (rm U),
        Mimpl.law (Prep (tpow n ρ)) {u | ε + τ < trDist ρ (reconstruct dim mult T u)} ≤
          ENNReal.ofReal (η + δp + ζ)) ∧
    (∀ gs : Set Gate, IsFiniteUniversal gs → ∀ d : ℕ, 2 ≤ d →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 →
        let D : ℕ := Nat.choose (k + d ^ 2 - 1) (d ^ 2 - 1)
        let n : ℕ := ⌈(8 * ((D : ℝ) - 1) + 32 * Real.log (2 / η)) / ε ^ 2⌉₊
        let b := Nat.clog 2 d
        ∃ (a mb L : ℕ) (Q : InQCircuit (Fin n × (Fin k × Fin b)) a mb),
          OverGates gs Q.circ ∧ (Q.gates : ℝ) ≤ C * (k + 1 / ε + Real.log (1 / η) + 2) ^ c ∧
          ∀ ρ ∈ invStates (permOp k (Fin d)),
            Q.law (fun x : Fin n → Fin k → Fin d => fun w => binDigits b (x w.1 w.2.1) w.2.2)
              (tpow n ρ) (decodeTypeOp L k d) {σ | ε < trDist ρ σ} ≤ ENNReal.ofReal η) := by sorry

end CovariantLearning
