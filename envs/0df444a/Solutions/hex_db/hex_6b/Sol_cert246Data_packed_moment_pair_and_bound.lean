-- Prove2me | solution 1 for cert246Data.packed_moment_pair_and_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:19:17.498175+00:00
-- url     : https://prove2.me/submissions/965f7251-834a-4e08-99fe-5a1659262709

import Theorems.hex_6d.hex_b6.Thm_cert246Data_nilResultBound_block_sound
import Theorems.hex_cc.hex_8d.Thm_cert246Data_binomial_fields_50
import Theorems.hex_18.hex_b4.Thm_cert246Data_moment_result_rows_50
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

/- Combined coefficient and reconstruction lemmas, specialized below. -/
namespace PG246Reconstruction
private theorem gatedScan_congr (used : ℕ → Bool) (value₁ value₂ : ℕ → ℕ) :
    ∀ count cursor accumulator, (∀ i < count, value₁ (cursor + i) = value₂ (cursor + i)) →
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator' ↦ accumulator')
        (fun _ inductionHypothesis cursor' accumulator' ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator' (Nat.add accumulator' (value₁ cursor')) (used cursor')))
        count cursor accumulator =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator' ↦ accumulator')
        (fun _ inductionHypothesis cursor' accumulator' ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator' (Nat.add accumulator' (value₂ cursor')) (used cursor')))
        count cursor accumulator := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count inductionHypothesis =>
      intro cursor accumulator hvalues
      dsimp only
      rw [show value₁ cursor = value₂ cursor by simpa using hvalues 0 (Nat.succ_pos count)]
      refine inductionHypothesis cursor.succ _ fun i hi ↦ ?_
      have hshift := hvalues (i + 1) (by omega)
      rwa [(by omega : cursor + (i + 1) = cursor.succ + i)] at hshift

private theorem levelScan_sound (check : ℕ → Bool) :
    ∀ fuel cursor,
      Nat.rec (motive := fun _ ↦ ℕ → Bool)
        (fun _ ↦ true)
        (fun _ inductionHypothesis level ↦
          Bool.rec false (inductionHypothesis (Nat.succ level)) (check level))
        fuel cursor = true →
      ∀ level, cursor ≤ level → level < cursor + fuel → check level = true := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ level _ hupper ↦ absurd hupper (by omega)
  | succ fuel inductionHypothesis =>
      intro cursor hscan level hlower hupper
      dsimp only at hscan
      rcases hcheck : check cursor with _ | _
      · simp [hcheck] at hscan
      · rcases Nat.eq_or_lt_of_le hlower with rfl | hlower'
        · exact hcheck
        · rw [hcheck] at hscan
          exact inductionHypothesis cursor.succ hscan level hlower' (by omega)

/-- The primitive reference builder of the coefficient check computes `Nat.choose`. -/
theorem binomial_eq_choose (dimension level : ℕ) :
    cert246Data.binomial dimension level = Nat.choose dimension level := by
  induction level with
  | zero => exact (Nat.choose_zero_right dimension).symm
  | succ level inductionHypothesis =>
      change cert246Data.binomial dimension level * (dimension - level) / (level + 1) = _
      rw [inductionHypothesis, ← Nat.choose_succ_right_eq,
        Nat.mul_div_cancel _ (Nat.succ_pos level)]

/-- Every level of a checked coefficient table holds both binomial coefficients. -/
theorem coeffCheck_sound {dimension maxLevel coeffT : ℕ}
    (h : cert246Data.coeffCheck dimension maxLevel coeffT = true) (level : ℕ)
    (hlevel : level ≤ maxLevel) :
    Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
          340282366920938463463374607431768211455) 18446744073709551615 =
        Nat.choose (Nat.sub dimension 1) level ∧
      Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455) 64 = Nat.choose dimension level := by
  simpa only [Bool.and_eq_true, Nat.beq_eq, binomial_eq_choose] using levelScan_sound
    (fun level ↦ Bool.and
      (Nat.beq (Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455) 18446744073709551615)
        (cert246Data.binomial (Nat.sub dimension 1) level))
      (Nat.beq (Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
        340282366920938463463374607431768211455) 64)
        (cert246Data.binomial dimension level)))
    (Nat.succ maxLevel) 0 h level (Nat.zero_le level) (by omega)

private theorem bleBranch_eq_min (count maxLevel : ℕ) :
    Bool.rec (motive := fun _ ↦ ℕ) maxLevel count (Nat.ble count maxLevel) =
      Nat.min count maxLevel := by
  rcases hble : Nat.ble count maxLevel with _ | _
  · have hgt : ¬count ≤ maxLevel := by
      simpa only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] using hble
    rw [Nat.min_eq_min, min_eq_right (by omega : maxLevel ≤ count)]
  · rw [Nat.min_eq_min, min_eq_left (Nat.le_of_ble_eq_true hble)]

private theorem pairedRec_fst (used : ℕ → Bool) (first second : ℕ → ℕ) :
    ∀ count cursor firstAccumulator secondAccumulator,
      (Nat.rec (motive := fun _ ↦ ℕ → ℕ × ℕ → ℕ × ℕ)
        (fun _ state ↦ state)
        (fun _ inductionHypothesis cursor' state ↦
          inductionHypothesis cursor'.succ
            (Bool.rec state
              (Nat.add state.1 (first cursor'), Nat.add state.2 (second cursor'))
              (used cursor')))
        count cursor (firstAccumulator, secondAccumulator)).1 =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator ↦ accumulator)
        (fun _ inductionHypothesis cursor' accumulator ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator (Nat.add accumulator (first cursor')) (used cursor')))
        count cursor firstAccumulator := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count inductionHypothesis =>
      intro cursor firstAccumulator secondAccumulator
      dsimp only
      cases used cursor <;> exact inductionHypothesis _ _ _

private theorem pairedRec_snd (used : ℕ → Bool) (first second : ℕ → ℕ) :
    ∀ count cursor firstAccumulator secondAccumulator,
      (Nat.rec (motive := fun _ ↦ ℕ → ℕ × ℕ → ℕ × ℕ)
        (fun _ state ↦ state)
        (fun _ inductionHypothesis cursor' state ↦
          inductionHypothesis cursor'.succ
            (Bool.rec state
              (Nat.add state.1 (first cursor'), Nat.add state.2 (second cursor'))
              (used cursor')))
        count cursor (firstAccumulator, secondAccumulator)).2 =
      Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ)
        (fun _ accumulator ↦ accumulator)
        (fun _ inductionHypothesis cursor' accumulator ↦
          inductionHypothesis cursor'.succ
            (Bool.rec accumulator (Nat.add accumulator (second cursor')) (used cursor')))
        count cursor secondAccumulator := by
  intro count
  induction count with
  | zero => intros; rfl
  | succ count inductionHypothesis =>
      intro cursor firstAccumulator secondAccumulator
      dsimp only
      cases used cursor <;> exact inductionHypothesis _ _ _

/-- The split-level fused reconstruction has the same packed component as its pair fold. -/
theorem nilMomentPairPredLevels_fst {outWidth dimension coeffT maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ} {trees : Lean.RArray (Lean.RArray ℕ)} {s t : ℕ}
    (hcoeff : cert246Data.coeffCheck dimension maxLevel coeffT = true) :
    (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
      shifts pmasks widths masks trees s t).1 =
      cert246Data.nilMomentPairLevels outWidth dimension maxLevel sigEnc
        shifts pmasks widths masks trees s t := by
  unfold cert246Data.nilMomentPairPredLevels cert246Data.nilMomentPairLevels
  let count := Nat.add
    (cert246Data.sigCount (cert246Data.sigField sigEnc s))
    (cert246Data.sigCount (cert246Data.sigField sigEnc t))
  let entry : ℕ → ℕ := fun level ↦
    cert246Data.nilLevelAt shifts pmasks widths masks trees level (cert246Data.triIdx s t)
  let low : ℕ → ℕ := fun level ↦
    Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 18446744073709551615
  let high : ℕ → ℕ := fun level ↦
    Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 64
  let tableFirst : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.add (low level) (Nat.shiftLeft (high level) outWidth))
  let chooseFirst : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.add (Nat.choose (Nat.sub dimension 1) level)
      (Nat.shiftLeft (Nat.choose dimension level) outWidth))
  let second : ℕ → ℕ := fun level ↦ Nat.mul (entry level) (low level)
  let used : ℕ → Bool := fun level ↦ Nat.ble count (Nat.mul 2 level)
  have hlevels : ∀ i < Nat.min count maxLevel + 1,
      tableFirst (0 + i) = chooseFirst (0 + i) := by
    intro i hi
    obtain ⟨hlow, hhigh⟩ := coeffCheck_sound hcoeff i
      (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.min_le_right count maxLevel))
    simp only [tableFirst, chooseFirst, low, high, Nat.zero_add, hlow, hhigh]
  simpa only [count, entry, low, high, tableFirst, chooseFirst, second, used,
      bleBranch_eq_min] using
    (pairedRec_fst used tableFirst second (Nat.min count maxLevel + 1) 0 0 0).trans
      (gatedScan_congr used tableFirst chooseFirst (Nat.min count maxLevel + 1) 0 0 hlevels)

/-- The split-level fused reconstruction's second component is its predecessor fold. -/
theorem nilMomentPairPredLevels_snd {outWidth dimension coeffT maxLevel sigEnc : ℕ}
    {shifts pmasks widths masks : Lean.RArray ℕ} {trees : Lean.RArray (Lean.RArray ℕ)} {s t : ℕ}
    (hcoeff : cert246Data.coeffCheck dimension maxLevel coeffT = true) :
    (cert246Data.nilMomentPairPredLevels outWidth coeffT maxLevel sigEnc
      shifts pmasks widths masks trees s t).2 =
      cert246Data.nilMomentValueLevels (Nat.sub dimension 1) maxLevel sigEnc
        shifts pmasks widths masks trees s t := by
  unfold cert246Data.nilMomentPairPredLevels cert246Data.nilMomentValueLevels
  let count := Nat.add
    (cert246Data.sigCount (cert246Data.sigField sigEnc s))
    (cert246Data.sigCount (cert246Data.sigField sigEnc t))
  let entry : ℕ → ℕ := fun level ↦
    cert246Data.nilLevelAt shifts pmasks widths masks trees level (cert246Data.triIdx s t)
  let low : ℕ → ℕ := fun level ↦
    Nat.land (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 18446744073709551615
  let high : ℕ → ℕ := fun level ↦
    Nat.shiftRight (Nat.land (Nat.shiftRight coeffT (Nat.shiftLeft level 7))
      340282366920938463463374607431768211455) 64
  let first : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.add (low level) (Nat.shiftLeft (high level) outWidth))
  let tableSecond : ℕ → ℕ := fun level ↦ Nat.mul (entry level) (low level)
  let chooseSecond : ℕ → ℕ := fun level ↦
    Nat.mul (entry level) (Nat.choose (Nat.sub dimension 1) level)
  let used : ℕ → Bool := fun level ↦ Nat.ble count (Nat.mul 2 level)
  have hlevels : ∀ i < Nat.min count maxLevel + 1,
      tableSecond (0 + i) = chooseSecond (0 + i) := by
    intro i hi
    simp only [tableSecond, chooseSecond, low, Nat.zero_add, (coeffCheck_sound hcoeff i
      (Nat.le_trans (Nat.le_of_lt_succ hi) (Nat.min_le_right count maxLevel))).1]
  simpa only [count, entry, low, high, first, tableSecond, chooseSecond, used,
      bleBranch_eq_min] using
    (pairedRec_snd used first tableSecond (Nat.min count maxLevel + 1) 0 0 0).trans
      (gatedScan_congr used tableSecond chooseSecond (Nat.min count maxLevel + 1) 0 0 hlevels)

end PG246Reconstruction
open cert246Data PG246Reconstruction
theorem solution (s t : ℕ) (ht : t < 272) (hs : s ≤ t) :
    treeAt 7 127 512 (2^512 - 1) pairT (triIdx s t) =
      nilMomentPairLevels 256 50 24 sigEnc nilLevelShifts nilLevelPmasks
        nilLevelWidths nilLevelMasks nilLevelTrees s t ∧
    nilMomentValueLevels 49 24 sigEnc nilLevelShifts nilLevelPmasks
      nilLevelWidths nilLevelMasks nilLevelTrees s t < 2 ^ 256 := by
  have h := nilResultBound_block_sound (by decide) rfl
    (moment_result_rows_50 t ht) t le_rfl (Nat.lt_succ_self t) s hs
  rw [nilMomentPairPredLevels_fst binomial_fields_50.1,
      nilMomentPairPredLevels_snd binomial_fields_50.1] at h
  exact h
