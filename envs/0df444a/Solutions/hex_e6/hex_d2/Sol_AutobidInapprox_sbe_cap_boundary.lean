-- Prove2me | solution 1 for AutobidInapprox.sbe_cap_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:25:50.650573+00:00
-- url     : https://prove2.me/submissions/96da87ac-af34-4e87-8b46-39e6eece71c8

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium

noncomputable section
open Classical
open AutobidInapprox

namespace SBCB

def PI (ε M : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }

theorem hho (ε M : ℝ) (m : Fin 2 → ℝ) (i j : Fin 2) :
    (PI ε M).highestOther m i j = max ((PI ε M).bid m (1 - i) j) 0 := by
  unfold Instance.highestOther
  fin_cases i
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε M).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
    rw [this, Finset.fold_singleton]; rfl
  · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
      ext a; fin_cases a <;> simp
    show Finset.fold max 0 (fun i' => (PI ε M).bid m i' j)
      (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
    rw [this, Finset.fold_singleton]; rfl

/-- In any 0-approximate equilibrium autobidder 1 gets no part of item 0. -/
theorem x10_zero (ε M : ℝ) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (h : (PI ε M).IsApproxEquilibrium 0 m x) : x 1 0 = 0 := by
  obtain ⟨hm, hx, htop, -, -, -⟩ := h
  by_contra hne
  have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
  have := htop 1 0 hpos 0
  simp [Instance.bid, PI] at this
  linarith [(hm 0).1]

end SBCB

open SBCB

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 1 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    (∀ m x, I.IsEquilibrium m x → 1 + ε ≤ I.welfare x ∧ I.welfare x ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      I.IsEquilibrium ![1 / ε, 1] ![![1, t], ![0, 1 - t]] ∧
      I.welfare ![![1, t], ![0, 1 - t]] = 1 + t * ε + (1 - t)) := by
  intro I
  change (∀ m x, (PI ε (1 / ε)).IsEquilibrium m x →
      1 + ε ≤ (PI ε (1 / ε)).welfare x ∧ (PI ε (1 / ε)).welfare x ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (PI ε (1 / ε)).IsEquilibrium ![1 / ε, 1] ![![1, t], ![0, 1 - t]] ∧
      (PI ε (1 / ε)).welfare ![![1, t], ![0, 1 - t]] = 1 + t * ε + (1 - t))
  have hMone : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hinv : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have hinv1 : (1 : ℝ) ≤ ε⁻¹ := by simpa using hMone
  have hV : (PI ε (1 / ε)).Valid := by
    refine ⟨?_, hMone, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [PI] <;> linarith
    · intro j; simp [PI]
    · intro i j; simp [PI]
  have hNR : (PI ε (1 / ε)).NoReserve := ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨fun m x heq => ?_, fun t ht0 ht1 => ?_⟩
  · have h := exact_is_approx_equilibrium (PI ε (1 / ε)) hV hNR 0 le_rfl m x heq
    have x10 := x10_zero ε (1 / ε) m x h
    obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
    have hs0 := hsum 0
    have hs1 := hsum 1
    simp only [Fin.sum_univ_two] at hs0 hs1
    have x00 : x 0 0 = 1 := by linarith
    have x11 : x 1 1 = 1 - x 0 1 := by linarith
    have h01 := hx 0 1
    simp [Instance.welfare, Fin.sum_univ_two, PI, x00, x10, x11]
    constructor <;> nlinarith
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [PI, hinv1]
      · intro i j; fin_cases i <;> fin_cases j <;> simp <;> constructor <;> linarith
      · intro i j hij
        refine ⟨?_, ?_⟩
        · intro i'
          fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases i' <;>
            simp [Instance.bid, PI, hinv] <;> linarith
        · fin_cases i <;> fin_cases j <;> simp [Instance.effReserve, Instance.bid, PI, hinv] <;>
            linarith
      · intro j
        refine ⟨?_, ?_⟩
        · fin_cases j <;> simp [Fin.sum_univ_two]
        · intro hlt; fin_cases j <;> simp [Fin.sum_univ_two] at hlt
      · intro i; fin_cases i <;> simp only [Fin.sum_univ_two, Instance.price, Instance.effReserve, hho] <;>
          simp [Instance.bid, PI, hinv] <;> nlinarith
      · intro i hi; fin_cases i
        · simp [PI] at hi
        · simp only [Fin.sum_univ_two, Instance.price, Instance.effReserve, hho]
          simp [Instance.bid, PI, hinv]
    · simp [Instance.welfare, Fin.sum_univ_two, PI]
