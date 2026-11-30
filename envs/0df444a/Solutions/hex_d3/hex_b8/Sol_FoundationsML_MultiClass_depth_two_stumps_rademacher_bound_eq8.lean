-- Prove2me | solution 1 for FoundationsML.MultiClass.depth_two_stumps_rademacher_bound_eq8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:04.026988+00:00
-- url     : https://prove2.me/submissions/dc1cc33e-83b7-4832-a5c4-3d6c60767263

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Theorems.hex_10.hex_7a.Thm_FoundationsML_MultiClass_binary_class_rademacher_le_sqrt_log_patterns

open FoundationsML.MultiClass

namespace ST2Aux

variable {m d : ℕ}

/-- discretized threshold: the sample point with the largest coordinate value `≤ a`, if any -/
noncomputable def q (S : Fin m → (Fin d → ℝ)) (i : Fin d) (a : ℝ) : Option (Fin m) := by
  classical
  exact if h : ((Finset.univ : Finset (Fin m)).filter (fun j => S j i ≤ a)).Nonempty then
    some (Classical.choose (Finset.exists_max_image _ (fun j => S j i) h)) else none

/-- the discretized question on the sample -/
noncomputable def tb (S : Fin m → (Fin d → ℝ)) (i : Fin d) : Option (Fin m) → Fin m → Bool
  | none, _ => false
  | some k, j => decide (S j i ≤ S k i)

lemma tb_spec (S : Fin m → (Fin d → ℝ)) (i : Fin d) (a : ℝ) (j : Fin m) :
    decide (S j i ≤ a) = tb S i (q S i a) j := by
  classical
  unfold q
  split_ifs with h
  · have hc := Classical.choose_spec (Finset.exists_max_image _ (fun j => S j i) h)
    set k := Classical.choose (Finset.exists_max_image _ (fun j => S j i) h)
    have hk : S k i ≤ a := by simpa using hc.1
    simp only [tb, decide_eq_decide]
    constructor
    · intro hj; exact hc.2 j (by simpa using hj)
    · intro hj; exact hj.trans hk
  · simp only [tb, decide_eq_false_iff_not]
    intro hj; exact h ⟨j, by simpa using hj⟩

end ST2Aux

open ST2Aux in
open Finset in
theorem solution {m d : ℕ} (hm : 0 < m) (hd : 2 ≤ d) (S : Fin m → (Fin d → ℝ)) :
    let H : Set ((Fin d → ℝ) → ℝ) := {h | ∃ (i j : Fin d) (a b : ℝ) (g : Bool → Bool → ℝ),
      i ≠ j ∧ (∀ u v, g u v = 1 ∨ g u v = -1) ∧
      h = fun x => g (decide (x i ≤ a)) (decide (x j ≤ b))}
    (∃ P : Finset (Fin m → ℝ), P.card ≤ 16 * d * (d - 1) * (m + 1) ^ 2 ∧
      (∀ h ∈ H, (fun k => h (S k)) ∈ P) ∧ ∀ v ∈ P, ∀ k, v k = 1 ∨ v k = -1) ∧
    EmpiricalRademacherComplexity H S ≤
      Real.sqrt (2 * Real.log ((16 * d * (d - 1) * (m + 1) ^ 2 : ℕ) : ℝ) / m) := by
  intro H
  classical
  set sg : Bool → ℝ := fun b => if b then (1 : ℝ) else -1 with hsg
  set F : (Fin d × Fin d) × (Option (Fin m) × Option (Fin m) × (Bool → Bool → Bool)) →
      (Fin m → ℝ) := fun p => fun k => sg (p.2.2.2 (tb S p.1.1 p.2.1 k) (tb S p.1.2 p.2.2.1 k))
    with hF
  set P : Finset (Fin m → ℝ) := ((univ : Finset (Fin d)).offDiag ×ˢ
      (univ : Finset (Option (Fin m) × Option (Fin m) × (Bool → Bool → Bool)))).image F with hPdef
  have hcard : P.card ≤ 16 * d * (d - 1) * (m + 1) ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, offDiag_card, card_univ, card_univ]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
      Fintype.card_bool]
    have : d * d - d = d * (d - 1) := by
      rw [Nat.mul_sub, mul_one]
    rw [this]
    ring_nf
    exact le_refl _
  have hsgb : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ b, sg b = s := by
    intro s hs; rcases hs with hs | hs
    · exact ⟨true, by simp [hsg, hs]⟩
    · exact ⟨false, by simp [hsg, hs]⟩
  have hmem : ∀ h ∈ H, (fun k => h (S k)) ∈ P := by
    rintro h ⟨i, j, a, b, g, hij, hg, rfl⟩
    rw [hPdef, mem_image]
    choose gb hgb using fun u v => hsgb (g u v) (hg u v)
    refine ⟨((i, j), (q S i a, q S j b, gb)), ?_, ?_⟩
    · simp [mem_offDiag, hij]
    · funext k
      simp only [hF]
      rw [← tb_spec, ← tb_spec, hgb]
  have hpm : ∀ v ∈ P, ∀ k, v k = 1 ∨ v k = -1 := by
    intro v hv k
    rw [hPdef, mem_image] at hv
    obtain ⟨p, _, rfl⟩ := hv
    simp only [hF, hsg]
    split_ifs <;> simp
  refine ⟨⟨P, hcard, hmem, hpm⟩, ?_⟩
  have h0 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hHne : H.Nonempty :=
    ⟨fun x => (fun _ _ => (1 : ℝ)) (decide (x ⟨0, by omega⟩ ≤ 0)) (decide (x ⟨1, by omega⟩ ≤ 0)),
      ⟨0, by omega⟩, ⟨1, by omega⟩, 0, 0, fun _ _ => 1, h0, fun _ _ => Or.inl rfl, rfl⟩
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
