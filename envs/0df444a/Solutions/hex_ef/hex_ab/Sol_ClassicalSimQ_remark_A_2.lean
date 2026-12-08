-- Prove2me | solution 1 for ClassicalSimQ.remark_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T09:18:17.496528+00:00
-- url     : https://prove2.me/submissions/54c002d5-22a0-4e75-ad9d-2f29eccdcb0a

import Mathlib
import Definitions.hex_d8.hex_85.Def_ClassicalSimQ_Sim

open MeasureTheory ClassicalSimQ
open scoped ComplexOrder Matrix

/-! Solution to `ClassicalSimQ.remark_A_2` (de Gois, Santos, Vieira, arXiv:2609.04182v1, Remark A.2).
(i) Pad the message alphabet `Fin dC` to `Fin (dC + m)`: the encoder never sends the new symbols,
and their decoders are uniform. (ii) Restrict through the isometry `V : ℂ^dQ → ℂ^dQ'`:
states `ρ ↦ VρVᴴ`, POVMs `M_b ↦ V M_b Vᴴ + (1 - VVᴴ)/n`; then `tr(VρVᴴ M'_b) = tr(ρ M_b)`.
No reused code. -/

universe v

theorem simQ_part1 (dQ dC dC' : ℕ) (h : dC ≤ dC') (hS : Sim.{v} dQ dC) : Sim.{v} dQ dC' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨S⟩ := hS
  let pA' : Fin (dC + m) → State dQ → S.Λ → ℝ :=
    fun c ρ l => Fin.addCases (motive := fun _ => ℝ) (fun i => S.pA i ρ l) (fun _ => 0) c
  let pB' : (n : ℕ) → Fin n → POVM dQ n → Fin (dC + m) → S.Λ → ℝ := fun n b M c l =>
    Fin.addCases (motive := fun _ => ℝ) (fun i => S.pB n b M i l) (fun _ => 1 / (n : ℝ)) c
  refine ⟨ClassicalSim.mk S.Λ S.μ pA' pB' ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro c ρ l
    induction c using Fin.addCases with
    | left i => simpa only [pA', pB', Fin.addCases_left] using S.pA_nonneg i ρ l
    | right i => simp only [pA', Fin.addCases_right, le_refl]
  · intro ρ l
    rw [Fin.sum_univ_add]
    simp only [pA', Fin.addCases_left, Fin.addCases_right, Finset.sum_const_zero, add_zero]
    exact S.pA_sum ρ l
  · intro n hn b M c l
    induction c using Fin.addCases with
    | left i => simpa only [pA', pB', Fin.addCases_left] using S.pB_nonneg n hn b M i l
    | right i => simp only [pB', Fin.addCases_right]; positivity
  · intro n hn M c l
    induction c using Fin.addCases with
    | left i => simpa only [pA', pB', Fin.addCases_left] using S.pB_sum n hn M i l
    | right i =>
      simp only [pB', Fin.addCases_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
  · intro c
    induction c using Fin.addCases with
    | left i => simpa only [pA', pB', Fin.addCases_left] using S.pA_meas i
    | right i => simpa only [pA', pB', Fin.addCases_right] using measurable_const
  · intro n hn b c
    induction c using Fin.addCases with
    | left i => simpa only [pA', pB', Fin.addCases_left] using S.pB_meas n hn b i
    | right i => simpa only [pA', pB', Fin.addCases_right] using measurable_const
  · intro n hn ρ M b
    rw [S.exact n hn ρ M b]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
    simp only [pA', pB']
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero]

/-- The isometry `ℂ^a → ℂ^b` (`a ≤ b`) embedding the first `a` coordinates. -/
noncomputable def simEmb (a b : ℕ) : Matrix (Fin b) (Fin a) ℂ :=
  fun i j => if (i : ℕ) = j then 1 else 0

lemma simEmb_isometry {a b : ℕ} (h : a ≤ b) : (simEmb a b)ᴴ * simEmb a b = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, simEmb, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨j, lt_of_lt_of_le j.2 h⟩]
  · simp [Fin.ext_iff]
  · intro i _ hi
    have : (i : ℕ) ≠ j := fun hij => hi (Fin.ext hij)
    simp [this]
  · intro hn; exact absurd (Finset.mem_univ _) hn

lemma simEmb_cancel {a b : ℕ} {α : Type*} (h : a ≤ b) (X : Matrix (Fin a) α ℂ) :
    (simEmb a b)ᴴ * (simEmb a b * X) = X := by
  rw [← Matrix.mul_assoc, simEmb_isometry h, Matrix.one_mul]

theorem simQ_part2 (dQ dQ' dC : ℕ) (h : dQ ≤ dQ') (hS : Sim.{v} dQ' dC) : Sim.{v} dQ dC := by
  obtain ⟨S⟩ := hS
  have hVV := simEmb_isometry h
  -- the lifted state `V ρ Vᴴ`
  let liftS : State dQ → State dQ' := fun ρ =>
    ⟨simEmb dQ dQ' * ρ.1 * (simEmb dQ dQ')ᴴ, ρ.2.1.mul_mul_conjTranspose_same _, by
      rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]; exact ρ.2.2⟩
  -- the complement projection `Q = 1 - V Vᴴ`
  let Q : Matrix (Fin dQ') (Fin dQ') ℂ := 1 - simEmb dQ dQ' * (simEmb dQ dQ')ᴴ
  have hQQ : Qᴴ * Q = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, simEmb_cancel h]
    abel
  have hQ : Q.PosSemidef := hQQ ▸ Matrix.posSemidef_conjTranspose_mul_self Q
  -- the lifted POVM `V M_b Vᴴ + Q / n`
  let liftP : (n : ℕ) → 1 ≤ n → POVM dQ n → POVM dQ' n := fun n hn M =>
    ⟨fun b => simEmb dQ dQ' * M.1 b * (simEmb dQ dQ')ᴴ + ((n : ℝ)⁻¹) • Q,
      fun b => ((M.2.1 b).mul_mul_conjTranspose_same _).add (hQ.smul (by positivity)), by
      rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, M.2.2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)), one_smul, Matrix.mul_one]
      simp only [Q, add_sub_cancel]⟩
  have htr : ∀ n (hn : 1 ≤ n) (ρ : State dQ) (M : POVM dQ n) (b : Fin n),
      ((liftS ρ).1 * (liftP n hn M).1 b).trace = (ρ.1 * M.1 b).trace := by
    intro n hn ρ M b
    simp only [liftS, liftP, Q, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_assoc, simEmb_cancel h,
      sub_self, smul_zero, add_zero]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
  have hliftS : Continuous liftS :=
    (((continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const)).subtype_mk _
  have hliftP : ∀ n (hn : 1 ≤ n), Continuous (liftP n hn) := fun n hn =>
    (continuous_pi fun b => (((continuous_const.matrix_mul
      ((continuous_apply b).comp continuous_subtype_val)).matrix_mul continuous_const).add
        continuous_const)).subtype_mk _
  refine ⟨ClassicalSim.mk S.Λ S.μ (fun c ρ l => S.pA c (liftS ρ) l)
    (fun n b M c l => if hn : 1 ≤ n then S.pB n b (liftP n hn M) c l else 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro c ρ l; exact S.pA_nonneg c _ l
  · intro ρ l; exact S.pA_sum _ l
  · intro n hn b M c l; simp only [dif_pos hn]; exact S.pB_nonneg n hn b _ c l
  · intro n hn M c l; simp only [dif_pos hn]; exact S.pB_sum n hn _ c l
  · intro c; exact (S.pA_meas c).comp (hliftS.measurable.prodMap measurable_id)
  · intro n hn b c
    simp only [dif_pos hn]
    exact (S.pB_meas n hn b c).comp ((hliftP n hn).measurable.prodMap measurable_id)
  · intro n hn ρ M b
    rw [← htr n hn ρ M b, S.exact n hn (liftS ρ) (liftP n hn M) b]
    simp only [dif_pos hn]

theorem solution :
    (∀ dQ dC dC' : ℕ, dC ≤ dC' → Sim.{v} dQ dC → Sim.{v} dQ dC') ∧
    (∀ dQ dQ' dC : ℕ, dQ ≤ dQ' → Sim.{v} dQ' dC → Sim.{v} dQ dC) :=
  ⟨fun dQ dC dC' h hS => simQ_part1 dQ dC dC' h hS, fun dQ dQ' dC h hS => simQ_part2 dQ dQ' dC h hS⟩
