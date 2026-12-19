-- Prove2me | solution 1 for TrapClifford.inverse_composition
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T12:46:19.381414+00:00
-- url     : https://prove2.me/submissions/42702039-2189-46c7-8c09-7ea01410d3b8

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored

set_option autoImplicit false

open scoped ENNReal
open Matrix

open TrapClifford

namespace LIC

/-- A run of zero steps has not halted, so nothing is output within `0` steps. -/
lemma probWithin_zero (P : Program) (w : ℕ) (x : List ℕ) (E : List ℕ → Prop) :
    probWithin P w x 0 E = 0 := by
  classical
  unfold probWithin
  rw [ENNReal.div_eq_zero_iff]
  left
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ hτ
  simp [run, RAMState.init] at hτ

/-- The only parameter on `0` qubits. -/
def p0 : HFParam 0 := (0, 0, 0, 0)

lemma p0_mem : p0 ∈ hfParams 0 false := by
  refine ⟨Subsingleton.elim _ _, ?_, fun h => absurd h (by decide)⟩
  simp [p0, Matrix.det_isEmpty]

/-- On `0` qubits every Hadamard-free operator is the `1 × 1` identity. -/
lemma hfUnitary_zero (p : HFParam 0) : hfUnitary p = 1 := by
  funext y x
  have hxy : y = x := Subsingleton.elim _ _
  subst hxy
  have hb : y = toBits (p.2.2.2 *ᵥ zb y + p.1) := Subsingleton.elim _ _
  simp only [hfUnitary, Matrix.one_apply_eq]
  rw [if_pos hb]
  simp [quadPhase]

/-- The empty quantum circuit on `0` qubits. -/
def q0 : QCircuit := ⟨0, []⟩

/-- The empty linear circuit with no inputs and no outputs. -/
def l0 : LinCircuit (ZMod 2) := ⟨0, [], []⟩

lemma q0_impl (V : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) (hV : V = 1) : CliffImpl q0 0 V := by
  refine ⟨fun g hg => by simp [q0] at hg, le_refl _, 1, by simp, fun ψ => ?_⟩
  subst hV
  rw [one_smul, Matrix.one_mulVec]
  rfl

lemma l0_computes {a b : ℕ} (ha : a = 0) (hb : b = 0) (M : Matrix (Fin a) (Fin b) (ZMod 2)) :
    l0.Computes M := by
  subst ha; subst hb
  refine ⟨rfl, rfl, fun x => ?_⟩
  simp [l0, LinCircuit.eval]

/-- The trapdoor of the unique operator on `0` qubits: all circuits are empty. -/
def t0 : HFTrap :=
  { a := List.ofFn p0.1, b := List.ofFn p0.2.1, qApp := q0, qInv := q0, cTab := l0,
    cTabInv := l0, cGam := l0, cDel := l0, cDelInv := l0, cDelInvT := l0, cDelT := l0 }

lemma t0_isFor : t0.IsFor p0 0 := by
  refine ⟨rfl, rfl, q0_impl _ (hfUnitary_zero _), q0_impl _ (by rw [hfUnitary_zero, inv_one]),
    l0_computes rfl rfl _, l0_computes rfl rfl _, l0_computes rfl rfl _, l0_computes rfl rfl _,
    l0_computes rfl rfl _, l0_computes rfl rfl _, l0_computes rfl rfl _, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t0, q0, QCircuit.size]
  · simp [t0, q0, QCircuit.size]
  · simp [t0, q0]
  · simp [t0, q0]
  · intro C hC
    simp only [HFTrap.linCircuits, t0, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [l0, LinCircuit.size]

end LIC

/-- **Disproof of the Section 3.2 statement as formalized.** Its unconditional second part asks
for machines answering within `⌊C₀ (T + n)⌋` steps. At `n = 0` the empty trapdoor is a trapdoor
for the unique Hadamard-free operator with circuit-size bound `T = 0`, so the time bound is `0`;
but a word-RAM run of `0` steps never halts, so the required probability is `0`, not `1`. -/
theorem solution : ¬ (((StdLPN (ZMod 2) → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ borel : Bool,
        ∃ S : Machine, IsTrapHFDist borel true S ∧
          CliffTildeBounds true S (fun n => (n : ℝ) ^ (1 + δ))) ∧
      (StrongLPN (ZMod 2) → ∀ borel : Bool,
        ∃ S : Machine, IsTrapHFDist borel true S ∧ CliffTildeBounds true S (fun n => (n : ℝ)))) ∧
    ∀ k : ℕ, ∃ (Pq Pt : Machine) (C₀ : ℕ), ∀ (n : ℕ) (T : ℝ) (p₁ p₂ : HFParam n) (t₁ t₂ : HFTrap),
      T ≤ ((n : ℝ) + 2) ^ k →
      p₁ ∈ hfParams n false → p₂ ∈ hfParams n false → t₁.IsFor p₁ T → t₂.IsFor p₂ T →
      Pq.probWithin n (0 :: n :: (t₁.encode ++ t₂.encode)) ⌊(C₀ : ℝ) * (T + n)⌋₊
          (ActionCircuitsFor (hfUnitary p₁ * hfUnitary p₂) (tabHF p₁ * tabHF p₂)
            (tabInvHF p₂ * tabInvHF p₁) (C₀ * (T + n))) = 1 ∧
      Pq.probWithin n (1 :: n :: t₁.encode) ⌊(C₀ : ℝ) * (T + n)⌋₊
          (ActionCircuitsFor (hfUnitary p₁)⁻¹ (tabInvHF p₁) (tabHF p₁) (C₀ * (T + n))) = 1 ∧
      Pt.probWithin n (0 :: n :: (t₁.encode ++ t₂.encode)) ⌊(C₀ : ℝ) * (n + 1) * (T + n)⌋₊
          (fun o => ∃ (p : HFParam n) (t : HFTrap), p ∈ hfParams n false ∧
            (∃ c : ℂ, ‖c‖ = 1 ∧ hfUnitary p = c • (hfUnitary p₁ * hfUnitary p₂)) ∧
            t.IsFor p (C₀ * (T + n)) ∧ o = t.encode) = 1 ∧
      Pt.probWithin n (1 :: n :: t₁.encode) ⌊(C₀ : ℝ) * (n + 1) * (T + n)⌋₊
          (fun o => ∃ (p : HFParam n) (t : HFTrap), p ∈ hfParams n false ∧
            (∃ c : ℂ, ‖c‖ = 1 ∧ hfUnitary p = c • (hfUnitary p₁)⁻¹) ∧
            t.IsFor p (C₀ * (T + n)) ∧ o = t.encode) = 1) := by
  intro h
  obtain ⟨Pq, Pt, C₀, hC⟩ := h.2 0
  have h1 := (hC 0 0 LIC.p0 LIC.p0 LIC.t0 LIC.t0 (by norm_num) LIC.p0_mem LIC.p0_mem
    LIC.t0_isFor LIC.t0_isFor).1
  have h0 : ⌊(C₀ : ℝ) * ((0 : ℝ) + ((0 : ℕ) : ℝ))⌋₊ = 0 := by simp
  rw [h0] at h1
  unfold Machine.probWithin at h1
  rw [LIC.probWithin_zero] at h1
  exact zero_ne_one h1
