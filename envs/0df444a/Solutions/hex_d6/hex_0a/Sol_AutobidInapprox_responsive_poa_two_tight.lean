-- Prove2me | solution 1 for AutobidInapprox.responsive_poa_two_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:53:11.639893+00:00
-- url     : https://prove2.me/submissions/5794d9e3-2a2a-4c28-a2cf-cf9bdf906a9a

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_f2.hex_b3.Thm_AutobidInapprox_equilibrium_responsive
import Theorems.hex_b8.hex_31.Thm_AutobidInapprox_msafe_bounds

noncomputable section
open Classical
open AutobidInapprox

namespace RPTT

def PI (ε : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
def Pm (ε : ℝ) : Fin 2 → ℝ := ![2 / ε, 1]
def Px : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

theorem facts (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (PI ε).Valid ∧ (PI ε).NoReserve ∧ (PI ε).IsEquilibrium (Pm ε) Px ∧ (PI ε).welfare Px = 1 + ε ∧
      (PI ε).optAllocWelfare = 2 := by
  let I : Instance (Fin 2) (Fin 2) :=
    { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
  let m : Fin 2 → ℝ := ![2 / ε, 1]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]
  have hM : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have hMe : 2 / ε * ε = 2 := by field_simp
  -- second prices
  have hho : ∀ i j, I.highestOther m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j
    unfold Instance.highestOther
    fin_cases i
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0 = {1} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 0) = _
      rw [this, Finset.fold_singleton]; rfl
    · have : @Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1 = {0} := by
        ext a; fin_cases a <;> simp
      show Finset.fold max 0 (fun i' => I.bid m i' j)
        (@Finset.erase (Fin 2) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1) = _
      rw [this, Finset.fold_singleton]; rfl
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by simp [Instance.effReserve, I]
  have hprice : ∀ i j, I.price m i j = max (I.bid m (1 - i) j) 0 := by
    intro i j; unfold Instance.price; rw [heff, hho]
    exact max_eq_right (le_max_right _ _)
  show I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧ I.welfare x = 1 + ε ∧ I.optAllocWelfare = 2
  refine ⟨⟨?_, hM, fun _ => le_rfl, fun _ _ => le_rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [I] <;> linarith
  · intro i; fin_cases i <;> simp [m, I] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [x]
  · intro i j hx
    fin_cases i <;> fin_cases j <;> simp [x] at hx <;>
      refine ⟨fun i' => ?_, by rw [heff]; simp [Instance.bid, m, I]; positivity⟩ <;>
      fin_cases i' <;> simp [Instance.bid, m, I, hMe] <;> positivity
  · intro j
    refine ⟨by fin_cases j <;> simp [x, Fin.sum_univ_two], fun h => ?_⟩
    exfalso; fin_cases j <;> simp [x, Fin.sum_univ_two] at h
  · intro i
    simp only [Fin.sum_univ_two, hprice]
    fin_cases i <;> simp [x, Instance.bid, m, I] <;> linarith
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [x, Fin.sum_univ_two]
  · simp [Instance.welfare, Fin.sum_univ_two, x, I]
  · -- optimal welfare is 2
    have hbd : ∀ y : Fin 2 → Fin 2 → ℝ, IsAllocation y → I.welfare y ≤ 2 := by
      intro y hy
      obtain ⟨hy01, hy1⟩ := hy
      have h0 := hy1 0; have h1 := hy1 1
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [Instance.welfare, Fin.sum_univ_two, I]
      simp
      nlinarith [(hy01 0 1).1, (hy01 1 0).1, (hy01 0 0).1, (hy01 1 1).1]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [x],
          fun j => by fin_cases j <;> simp [x, Fin.sum_univ_two]⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
    · apply le_csSup
      · exact ⟨2, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩
      · refine ⟨![![1, 0], ![0, 1]], ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
          fun j => by fin_cases j <;> simp [Fin.sum_univ_two]⟩, ?_⟩
        simp [Instance.welfare, Fin.sum_univ_two, I]; norm_num

theorem msafe1 (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (μ : ℝ) : (PI ε).msafe μ 1 = 0 := by
  unfold Instance.msafe
  have hempty : {mi | 1 ≤ mi ∧ (PI ε).PacingDominated 1 mi} = ∅ := by
    ext mi
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro h1 ⟨m', hlt, hle, H⟩
    have hmo : ∀ i' : Fin 2, i' ≠ 1 → 1 ≤ (fun _ : Fin 2 => 1 / ε) i' ∧
        (fun _ : Fin 2 => 1 / ε) i' ≤ (PI ε).M := by
      intro i' _
      refine ⟨by rw [le_div_iff₀ hε]; linarith, ?_⟩
      show 1 / ε ≤ 2 / ε
      exact div_le_div_of_nonneg_right (by norm_num) hε.le
    have hcond : ∀ i' : Fin 2, i' ≠ 1 →
        (fun _ : Fin 2 => 1 / ε) i' * (PI ε).val i' 1 ≤ m' * (PI ε).val 1 1 := by
      intro i' hi'
      fin_cases i'
      · simp [PI]; field_simp; linarith
      · exact absurd rfl hi'
    have := H (fun _ => 1 / ε) hmo 1 hcond 0 (by decide)
    simp [PI] at this
    field_simp at this
    linarith
  rw [hempty, Real.sSup_empty, mul_zero]

end RPTT

open RPTT

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ) (hT : 1 ≤ T)
    (α β μ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsResponsive T α β μ m x ∧ I.seqWelfare T x = 1 + ε ∧
      I.optAllocWelfare = 2 := by
  obtain ⟨hV, hNR, heq, hW, hopt⟩ := facts ε hε hε1
  have hsafe : ∀ i, (PI ε).msafe μ i ≤ Pm ε i := by
    intro i
    fin_cases i
    · have hb := (msafe_bounds (PI ε) hV.2.1 μ hμ0 hμ1 0).2.1
      have hM : (0 : ℝ) ≤ (PI ε).M := by have := hV.2.1; linarith
      have : (1 - μ) * (PI ε).M ≤ (PI ε).M := by nlinarith
      show (PI ε).msafe μ 0 ≤ 2 / ε
      exact hb.trans this
    · show (PI ε).msafe μ 1 ≤ 1
      rw [msafe1 ε hε hε1 μ]; norm_num
  obtain ⟨hR, hWs⟩ := equilibrium_responsive (PI ε) hNR (Pm ε) Px heq T hT α β μ hα hβ hsafe
  exact ⟨PI ε, fun _ => Pm ε, fun _ => Px, hV, hNR, hR, hWs.trans hW, hopt⟩
