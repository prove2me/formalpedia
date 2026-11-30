-- Prove2me | solution 1 for WlocSk.NB.col_mk
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:01:09.810393+00:00
-- url     : https://prove2.me/submissions/22754bd1-07f7-4e3b-b699-7895e1ab633f

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Formalism.QuantumDeterminants WlocSk WlocSk.NB

theorem aux_mk {k r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) (p q : WlocSk.NB.Ix k r) :
    mkM A B C E F (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) = WlocSk.NB.blk A B C E F p q := by
  have h : ∀ s, (WlocSk.NB.posE k r).symm (WlocSk.NB.pos k r s) = s := fun s => (WlocSk.NB.posE k r).symm_apply_apply s
  unfold WlocSk.NB.mkM
  rw [h, h]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
variable (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ)
theorem _root_.solution (hA : LowId A) : UnitaryGroupBasics.col k r (mkM A B C E F)  := by
  have key : ∀ p q : WlocSk.NB.Ix k r, (WlocSk.NB.pos k r q).val ≤ r + k →
      ((WlocSk.NB.pos k r q).val ≤ (WlocSk.NB.pos k r p).val ∨ r ≤ (WlocSk.NB.pos k r p).val) →
      mkM A B C E F (WlocSk.NB.pos k r p) (WlocSk.NB.pos k r q) = if WlocSk.NB.pos k r p = WlocSk.NB.pos k r q then 1 else 0 := by
    intro p q hq h
    rw [aux_mk]
    have inj : (WlocSk.NB.pos k r p = WlocSk.NB.pos k r q) ↔ p = q := (WlocSk.NB.pos_inj).eq_iff
    simp only [inj]
    rcases q with b | c | b
    · have hb := b.isLt
      rcases p with a | j | a
      · have hle : b ≤ a := by
          have e1 : (WlocSk.NB.pos k r (Sum.inl b)).val = b.val := rfl
          have e2 : (WlocSk.NB.pos k r (Sum.inl a)).val = a.val := rfl
          rw [e1, e2] at h
          have := a.isLt
          rw [Fin.le_def]; omega
        simpa [WlocSk.NB.blk] using hA a b hle
      · simp [WlocSk.NB.blk]
      · simp [WlocSk.NB.blk]
    · have hc := c.isLt
      rcases p with a | j | a
      · have := a.isLt
        exfalso
        have e1 : (WlocSk.NB.pos k r (Sum.inr (Sum.inl c))).val = r + c.val := rfl
        have e2 : (WlocSk.NB.pos k r (Sum.inl a)).val = a.val := rfl
        rw [e1, e2] at h
        omega
      · simp [WlocSk.NB.blk]
      · simp [WlocSk.NB.blk]
    · have := b.isLt
      exfalso
      have e1 : (WlocSk.NB.pos k r (Sum.inr (Sum.inr b))).val = 2 * r + k - b.val := rfl
      rw [e1] at hq
      omega
  intro i j
  obtain ⟨p, rfl⟩ := (WlocSk.NB.posE k r).surjective i
  obtain ⟨q, rfl⟩ := (WlocSk.NB.posE k r).surjective j
  exact key p q

