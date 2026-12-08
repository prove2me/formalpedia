-- Prove2me | Theorems.hex_12.hex_08.Thm_CovariantLearning_theorem_18
-- name    : CovariantLearning.theorem_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:37.103197+00:00
-- url     : https://prove2.me/theorems/1208e8c1-8430-5339-a096-38e275f1be5c
-- title:
--   Theorem 18 — efficient finite-qubit approximation of the Hayashi measurement with O((t+q) polylog(t,q,1/τ,1/ζ)) gates
-- statement:
--   **Theorem 18** (efficient approximate Hayashi measurement on a qubit system), arXiv:2609.39280v1, p. 45. For every fixed finite universal gate set there are `C, c > 0` such that for every `t`, `q ≥ 2` (Sec. 2.4) and `0 < τ, ζ < 1/2` some qubit circuit with at most `C (t + q) (log(t + q + τ⁻¹ + ζ⁻¹ + 2))^c` gates outputs, on every density operator `ρ` supported on `Sym^t(ℂ^q)`, a discretized unit vector `û = z/‖z‖₂` (`z` a complex integer vector read from the measured wires) whose law admits a coupling with the Hayashi law of `ρ` such that `Prob[‖û - u‖₂ > τ] ≤ ζ`.
--
--   Differences from the source:
--   - encoding: gate complexity with no computational model fixed → circuits of one- and two-qubit gates over any finite universal gate set gs (constants depend on gs), ⌈log₂ d⌉-qubit binary registers, clean ancillas, final computational-basis measurement, NAND post-processing counted, fixed-point outputs; reason: the paper fixes no model; the standard model changes only constants and polynomial factors
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - encoding: "outputs a discretized unit vector û" → û = z/‖z‖₂ with Re z_i, Im z_i read as two's-complement integers from fixed ancilla blocks (an arbitrary fixed unit vector if z = 0); the gate count covers the quantum circuit, not the final normalization; reason: Eq. (306); the paper counts the occupation encoding and the QHTs only
--   - reading: the Hayashi measurement of Sec. 2.4, set up for "an unknown pure state |ψ⟩ ∈ ℂ^q for q ≥ 2" (the result itself states no range for t, q) → q ≥ 2 and every t ≥ 0; reason: Sec. 2.4 (p. 9) defines the Hayashi measurement used here in the setting q ≥ 2; no restriction on t is stated or added
-- source:
--   arXiv:2609.39280v1, Theorem 18, p. 45

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits
import Definitions.hex_d5.hex_ee.Def_CovariantLearning_HayashiImpl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 18** (efficient approximate Hayashi measurement on a qubit system),
arXiv:2609.39280v1, p. 45. For every fixed finite universal gate set there are `C, c > 0` such that
for every `t`, `q ≥ 2` (Sec. 2.4) and `0 < τ, ζ < 1/2` some qubit circuit with at most
`C (t + q) (log(t + q + τ⁻¹ + ζ⁻¹ + 2))^c` gates outputs, on every density operator `ρ` supported on
`Sym^t(ℂ^q)`, a discretized unit vector `û = z/‖z‖₂` (`z` a complex integer vector read from the
measured wires) whose law admits a coupling with the Hayashi law of `ρ` such that
`Prob[‖û - u‖₂ > τ] ≤ ζ`. -/
theorem theorem_18 (gs : Set Gate) (hgs : IsFiniteUniversal gs) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t q : ℕ, 2 ≤ q → ∀ τ ζ : ℝ, 0 < τ → τ < 1 / 2 →
      0 < ζ → ζ < 1 / 2 →
      ∃ (a B : ℕ) (circ : List (GateApp ((Fin t × Fin (Nat.clog 2 q)) ⊕ Fin a))),
        OverGates gs circ ∧
        (circ.length : ℝ) ≤ C * (t + q) * Real.log (t + q + 1 / τ + 1 / ζ + 2) ^ c ∧
        ∀ ρ : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ, IsDensity ρ →
          SupportedOn (symSubspace t (Fin q)) ρ →
          let E := encMat (withAnc (Wa := Fin a) (quditsEnc t q))
          ∃ π : MeasureTheory.Measure ((Fin q → ℂ) × (Fin q → ℂ)),
            π.map Prod.fst = outLaw (circU circ * (E * ρ * Eᴴ) * (circU circ)ᴴ)
              (fun cfg => decodeGridVec q B (fun j => cfg (Sum.inr j))) ∧
            π.map Prod.snd = hayashiLaw t ρ ∧
            π {p | τ < vnorm (p.1 - p.2)} ≤ ENNReal.ofReal ζ := by sorry

end CovariantLearning
