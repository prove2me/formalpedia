-- Prove2me | solution 1 for InterdepComplexity.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:21:50.936918+00:00
-- url     : https://prove2.me/submissions/96f2beb4-ebee-4bb1-bc02-2cca19619735

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses

set_option autoImplicit false

namespace InterdepComplexity.L21
open Finset

variable {n k : ℕ}

/-- `‖s‖₁` (0-based signals) -/
def lev (s : Profile n k) : ℕ := ∑ j, (s j).val

theorem lev_update (s : Profile n k) (j : Fin n) (t : Fin k) :
    lev (Function.update s j t) = (∑ l ∈ univ.erase j, (s l).val) + t.val := by
  unfold lev
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

/-- the construction of Lemma 2.1: `v_i(s) = ρ_i(s) · (2/ε)^{‖s‖₁}` -/
noncomputable def vE (ρ : Fin n → Profile n k → ℝ) (ε : ℝ) : Fin n → Profile n k → ℝ :=
  fun i s => ρ i s * (2 / ε) ^ lev s

section
variable (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ) (ε : ℝ) (hε : 0 < ε)
  (hε1 : ε ≤ 1) (hερ : ∀ i s, ε ≤ ρ i s)
include hρ hε hε1 hερ

theorem M_ge : 2 ≤ 2 / ε := by
  rw [le_div_iff₀ hε]; linarith

theorem vE_pos (i : Fin n) (s : Profile n k) : 0 < vE ρ ε i s := by
  have := M_ge ρ hρ ε hε hε1 hερ
  unfold vE; exact mul_pos (hρ.1 i s).1 (pow_pos (by linarith) _)

theorem vE_lt (i j : Fin n) (s s' : Profile n k) (h : lev s < lev s') : vE ρ ε i s < vE ρ ε j s' := by
  have hM := M_ge ρ hρ ε hε hε1 hερ
  set M := 2 / ε with hMdef
  have hP : 0 < M ^ lev s := pow_pos (by linarith) _
  have h1 : M ^ (lev s + 1) ≤ M ^ lev s' := pow_le_pow_right₀ (by linarith) h
  have h2 : ε * M = 2 := by rw [hMdef]; field_simp
  have hρi := (hρ.1 i s).2
  have hρj := hερ j s'
  unfold vE
  rw [pow_succ] at h1
  calc ρ i s * M ^ lev s ≤ M ^ lev s := by nlinarith
    _ < ε * (M ^ lev s * M) := by nlinarith
    _ ≤ ρ j s' * M ^ lev s' := by
        apply mul_le_mul hρj h1 (by positivity) (le_trans hε.le hρj)

theorem vE_strict : IsStrictlyIncreasing (vE ρ ε) := by
  intro i j s t t' h
  apply vE_lt ρ hρ ε hε hε1 hερ
  rw [lev_update, lev_update]
  have : t.val < t'.val := h
  omega

theorem iSup_vE (s : Profile n k) : (⨆ j, vE ρ ε j s) = (2 / ε) ^ lev s := by
  obtain ⟨i0, hi0⟩ := hρ.2 s
  have : Nonempty (Fin n) := ⟨i0⟩
  have hM := M_ge ρ hρ ε hε hε1 hερ
  have hP : 0 < (2 / ε) ^ lev s := pow_pos (by linarith) _
  apply le_antisymm
  · apply ciSup_le; intro j
    unfold vE; have := (hρ.1 j s).2; nlinarith
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove i0 (by unfold vE; rw [hi0, one_mul])

theorem iInf_inv_vE (s : Profile n k) : (⨅ j, 1 / vE ρ ε j s) = 1 / (2 / ε) ^ lev s := by
  obtain ⟨i0, hi0⟩ := hρ.2 s
  have : Nonempty (Fin n) := ⟨i0⟩
  have hM := M_ge ρ hρ ε hε hε1 hερ
  have hP : 0 < (2 / ε) ^ lev s := pow_pos (by linarith) _
  apply le_antisymm
  · exact ciInf_le_of_le (Set.finite_range _).bddBelow i0 (by unfold vE; rw [hi0, one_mul])
  · apply le_ciInf; intro j
    have hv := vE_pos ρ hρ ε hε hε1 hερ j s
    apply one_div_le_one_div_of_le hv
    unfold vE; have := (hρ.1 j s).2; nlinarith

theorem valueRatios_vE : valueRatios (vE ρ ε) = ρ := by
  funext i s
  unfold valueRatios
  rw [iSup_vE ρ hρ ε hε hε1 hερ]
  have hM := M_ge ρ hρ ε hε hε1 hερ
  have hP : 0 < (2 / ε) ^ lev s := pow_pos (by linarith) _
  unfold vE; field_simp

theorem costRatios_inv : costRatios (fun i s => 1 / vE ρ ε i s) = ρ := by
  funext i s
  unfold costRatios
  rw [iInf_inv_vE ρ hρ ε hε hε1 hερ]
  have hM := M_ge ρ hρ ε hε hε1 hερ
  have hP : 0 < (2 / ε) ^ lev s := pow_pos (by linarith) _
  have hρ0 := (hρ.1 i s).1
  unfold vE; field_simp

end

theorem exists_eps (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i s, ε ≤ ρ i s := by
  by_cases hne : Nonempty (Fin n × Profile n k)
  · obtain ⟨p, hp⟩ := Finite.exists_min (fun p : Fin n × Profile n k => ρ p.1 p.2)
    exact ⟨min (ρ p.1 p.2) 1, lt_min (hρ.1 _ _).1 one_pos, min_le_right _ _,
      fun i s => le_trans (min_le_left _ _) (hp (i, s))⟩
  · exact ⟨1, one_pos, le_rfl, fun i s => absurd ⟨(i, s)⟩ hne⟩

end InterdepComplexity.L21

open InterdepComplexity InterdepComplexity.L21 in
theorem solution {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : IsRatioCollection ρ) :
    (∃ v : Fin n → Profile n k → ℝ, (∀ i s, 0 < v i s) ∧ IsStrictlyIncreasing v ∧
      valueRatios v = ρ) ∧
    (∃ c : Fin n → Profile n k → ℝ, (∀ i s, 0 < c i s) ∧ IsStrictlyDecreasing c ∧
      costRatios c = ρ) := by
  obtain ⟨ε, hε, hε1, hερ⟩ := exists_eps ρ hρ
  refine ⟨⟨vE ρ ε, vE_pos ρ hρ ε hε hε1 hερ, vE_strict ρ hρ ε hε hε1 hερ,
    valueRatios_vE ρ hρ ε hε hε1 hερ⟩, ⟨fun i s => 1 / vE ρ ε i s, fun i s => by
      have := vE_pos ρ hρ ε hε hε1 hερ i s; positivity, ?_, costRatios_inv ρ hρ ε hε hε1 hερ⟩⟩
  intro i j s t t' h
  exact one_div_lt_one_div_of_lt (vE_pos ρ hρ ε hε hε1 hερ _ _) (vE_strict ρ hρ ε hε hε1 hερ i j s t t' h)
