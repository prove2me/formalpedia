-- Prove2me | solution 1 for FoundationsML.MultiClass.boosting_stumps_rademacher_bound_eq7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:04.053613+00:00
-- url     : https://prove2.me/submissions/678cda58-b5e2-4015-a1f5-5930311bf72c

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Theorems.hex_10.hex_7a.Thm_FoundationsML_MultiClass_binary_class_rademacher_le_sqrt_log_patterns

open FoundationsML.MultiClass

open Finset in
theorem solution {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (S : Fin m → (Fin d → ℝ)) :
    let H : Set ((Fin d → ℝ) → ℝ) := {h | ∃ (c : Fin d) (θ s : ℝ), (s = 1 ∨ s = -1) ∧
      h = fun x => if x c ≤ θ then s else -s}
    (∃ P : Finset (Fin m → ℝ), P.card ≤ 2 * m * d ∧ (∀ h ∈ H, (fun i => h (S i)) ∈ P) ∧
      ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1) ∧
    EmpiricalRademacherComplexity H S ≤ Real.sqrt (2 * Real.log (2 * m * d) / m) := by
  intro H
  set sg : Bool → ℝ := fun b => if b then (1 : ℝ) else -1 with hsg
  set P : Finset (Fin m → ℝ) := (univ : Finset (Fin d × Fin m × Bool)).image
    (fun p => fun i => if S i p.1 ≤ S p.2.1 p.1 then sg p.2.2 else -sg p.2.2) with hPdef
  have hcard : P.card ≤ 2 * m * d := by
    calc P.card ≤ (univ : Finset (Fin d × Fin m × Bool)).card := card_image_le
      _ = 2 * m * d := by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring
  have hsgb : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ b, sg b = s := by
    intro s hs; rcases hs with hs | hs
    · exact ⟨true, by simp [hsg, hs]⟩
    · exact ⟨false, by simp [hsg, hs]⟩
  have hsgn : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ b, sg b = -s := by
    intro s hs; rcases hs with hs | hs
    · exact ⟨false, by simp [hsg, hs]⟩
    · exact ⟨true, by simp [hsg, hs]⟩
  have hmem : ∀ h ∈ H, (fun i => h (S i)) ∈ P := by
    rintro h ⟨c, θ, s, hs, rfl⟩
    rw [hPdef, mem_image]
    by_cases hex : ∃ i, S i c ≤ θ
    · -- the largest sample value below θ
      set T := (univ : Finset (Fin m)).filter (fun i => S i c ≤ θ)
      have hT : T.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [T, hi]⟩
      obtain ⟨k, hk, hkmax⟩ := exists_max_image T (fun i => S i c) hT
      have hkθ : S k c ≤ θ := by simpa [T] using hk
      obtain ⟨b, hb⟩ := hsgb s hs
      refine ⟨(c, k, b), mem_univ _, ?_⟩
      funext i
      simp only [hb]
      by_cases hi : S i c ≤ θ
      · have : S i c ≤ S k c := hkmax i (by simp [T, hi])
        simp [this, hi]
      · have : ¬ S i c ≤ S k c := fun h' => hi (h'.trans hkθ)
        simp [this, hi]
    · push Not at hex
      obtain ⟨k, _, hkmax⟩ := exists_max_image (univ : Finset (Fin m)) (fun i => S i c)
        ⟨⟨0, hm⟩, mem_univ _⟩
      obtain ⟨b, hb⟩ := hsgn s hs
      refine ⟨(c, k, b), mem_univ _, ?_⟩
      funext i
      have h1 : S i c ≤ S k c := hkmax i (mem_univ _)
      have h2 : ¬ S i c ≤ θ := not_le.2 (hex i)
      simp [h1, h2, hb]
  have hpm : ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1 := by
    intro v hv i
    rw [hPdef, mem_image] at hv
    obtain ⟨⟨c, k, b⟩, _, rfl⟩ := hv
    by_cases hc : S i c ≤ S k c <;> cases b <;> simp [hsg, hc]
  refine ⟨⟨P, hcard, hmem, hpm⟩, ?_⟩
  have hHne : H.Nonempty := ⟨fun x => if x ⟨0, hd⟩ ≤ 0 then 1 else -1, ⟨0, hd⟩, 0, 1, Or.inl rfl, rfl⟩
  have hmas := binary_class_rademacher_le_sqrt_log_patterns hm H hHne S P hmem hpm
  refine hmas.trans (Real.sqrt_le_sqrt ?_)
  have hPpos : (0 : ℝ) < P.card := by
    obtain ⟨h0, hh0⟩ := hHne
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem h0 hh0⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  apply div_le_div_of_nonneg_right _ hmR.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log hPpos
  exact_mod_cast hcard
