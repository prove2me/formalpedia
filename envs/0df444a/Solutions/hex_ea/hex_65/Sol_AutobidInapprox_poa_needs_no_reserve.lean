-- Prove2me | solution 1 for AutobidInapprox.poa_needs_no_reserve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:44:03.819883+00:00
-- url     : https://prove2.me/submissions/811c1a47-7edb-483e-9a88-c98a30694b32

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace PNNR

def PI : Instance (Fin 1) (Fin 1) :=
  { val := fun _ _ => 1, M := 1, reserve := fun _ => 2, signal := fun _ _ => 0 }

theorem heff (i : Fin 1) (j : Fin 1) : PI.effReserve i j = 2 := by
  unfold Instance.effReserve; simp [PI]

end PNNR

open PNNR

theorem solution :
    let I : Instance (Fin 1) (Fin 1) :=
      { val := fun _ _ => 1, M := 1, reserve := fun _ => 2, signal := fun _ _ => 0 }
    I.Valid ∧ (∃ m x, I.IsEquilibrium m x) ∧
      (∀ m x, I.IsEquilibrium m x → I.welfare x = 0) ∧ I.optAllocWelfare = 1 := by
  intro I
  change PI.Valid ∧ (∃ m x, PI.IsEquilibrium m x) ∧
      (∀ m x, PI.IsEquilibrium m x → PI.welfare x = 0) ∧ PI.optAllocWelfare = 1
  refine ⟨⟨fun _ _ => by simp [PI], le_rfl, fun _ => by simp [PI], fun _ _ => le_rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 1, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; simp [PI]
    · intro i j; simp
    · intro i j h; simp at h
    · intro j
      refine ⟨by simp, fun _ i _ => ?_⟩
      rw [heff]
      refine ⟨by norm_num, ?_⟩
      simp [Instance.bid, PI]
    · intro i; simp
    · intro i hi; simp [PI] at hi
  · intro m x heq
    obtain ⟨hm, hx, htop, -, -, -⟩ := heq
    have hx0 : ∀ i j, x i j = 0 := by
      intro i j
      rcases (hx i j).1.lt_or_eq with hpos | h0
      · exfalso
        have h2 := (htop i j hpos).2
        rw [heff] at h2
        have := (hm i).2
        simp [Instance.bid, PI] at h2 this
        linarith
      · exact h0.symm
    simp [Instance.welfare, hx0]
  · unfold Instance.optAllocWelfare
    apply IsGreatest.csSup_eq
    refine ⟨⟨fun _ _ => 1, ⟨fun _ _ => by norm_num, fun _ => by simp⟩, ?_⟩, ?_⟩
    · simp [Instance.welfare, PI]
    · rintro w ⟨y, ⟨hy, hsum⟩, rfl⟩
      have := hsum 0
      simp [Instance.welfare, PI] at this ⊢
      linarith
