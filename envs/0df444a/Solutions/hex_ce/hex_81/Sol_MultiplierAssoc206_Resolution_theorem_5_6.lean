-- Prove2me | solution 1 for MultiplierAssoc206.Resolution.theorem_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:18:29.297704+00:00
-- url     : https://prove2.me/submissions/c4cde223-50ef-4863-b9d1-6513194490ac

import Mathlib
import Definitions.hex_03.hex_50.Def_MultiplierAssoc206_Resolution_Graph
import Theorems.hex_29.hex_60.Thm_MultiplierAssoc206_Resolution_theorem_2_1
import Theorems.hex_0e.hex_97.Thm_MultiplierAssoc206_Resolution_Infra_spm_width_lower_bound
namespace ISS56
open Classical MultiplierAssoc206.Resolution
variable {U V : Type} [Fintype U] [Fintype V] (E : Finset (U × V))
theorem mem_star' {w : U ⊕ V} {e : Edge E} : e ∈ star E w ↔ Incident w e := by
  unfold MultiplierAssoc206.Resolution.star; simp
theorem card_edge_le (Δ : ℕ) (hdeg : MaxDegLE E Δ) :
    Fintype.card (Edge E) ≤ Fintype.card U * Δ := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Edge E)))
    (t := (Finset.univ : Finset U)) (f := fun e => e.1.1) (by intro _ _; simp)
  rw [Finset.card_univ] at h
  rw [h, ← smul_eq_mul, ← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro u _
  have : (Finset.univ.filter (fun e : Edge E => e.1.1 = u)) = star E (Sum.inl u) := by
    ext e; rw [mem_star']; simp [Incident]
  rw [this]; exact hdeg _
theorem card_sig_le (Δ : ℕ) (hdeg : MaxDegLE E Δ) :
    Fintype.card (Σ w : U ⊕ V, ({e // e ∈ star E w} → Bool) → Bool) ≤
      (Fintype.card U + Fintype.card V) * 2 ^ (2 ^ Δ) := by
  rw [Fintype.card_sigma, ← Fintype.card_sum, ← smul_eq_mul, ← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro w _
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (hdeg w))
theorem numVars_le (Δ : ℕ) (hdeg : MaxDegLE E Δ) :
    numVars (SPM E) ≤ Fintype.card U * Δ + (Fintype.card U + Fintype.card V) * 2 ^ (2 ^ Δ) := by
  unfold numVars
  refine le_trans (Finset.card_le_univ _) ?_
  rw [Fintype.card_sum]
  exact Nat.add_le_add (card_edge_le E Δ hdeg) (card_sig_le E Δ hdeg)
theorem width_le (Δ : ℕ) (hΔ : 1 ≤ Δ) (hdeg : MaxDegLE E Δ) : cnfWidth (SPM E) ≤ Δ + 1 := by
  unfold cnfWidth
  apply Finset.sup_le
  intro C hC
  simp only [SPM, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union] at hC
  obtain ⟨w, hC | ⟨f, hC⟩⟩ := hC
  · simp only [CNF.rename, Finset.mem_image] at hC
    obtain ⟨C0, hC0, rfl⟩ := hC
    refine le_trans Finset.card_image_le ?_
    simp only [exactOne, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hC0
    rcases hC0 with rfl | ⟨p, _, rfl⟩
    · exact le_trans Finset.card_image_le (le_trans (hdeg w) (by omega))
    · exact le_trans (Finset.card_le_two) (by omega)
  · simp only [defZ, Finset.mem_image, Finset.mem_univ, true_and] at hC
    obtain ⟨β, rfl⟩ := hC
    unfold defClause
    refine le_trans (Finset.card_insert_le _ _) ?_
    have : (Finset.univ.image (fun e : {e // e ∈ star E w} =>
        (((Sum.inl e.1 : ExtVar E), !β e) : Literal (ExtVar E)))).card ≤ Δ := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_univ, Fintype.card_coe]; exact hdeg w
    omega
theorem unsat (hUV : Fintype.card U ≠ Fintype.card V) : Unsatisfiable (SPM E) := by
  intro a ha
  let x : Edge E → Bool := fun e => a (Sum.inl e)
  have hsat : ∀ w, ∀ C0 ∈ exactOne E w, ∃ l ∈ C0, x l.1 = l.2 := by
    intro w C0 hC0
    have hmem : C0.image (fun l => ((Sum.inl l.1 : ExtVar E), l.2)) ∈ SPM E := by
      simp only [SPM, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨w, Or.inl (Finset.mem_image.2 ⟨C0, hC0, rfl⟩)⟩
    obtain ⟨l', hl', hs⟩ := ha _ hmem
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hl'
    exact ⟨l, hl, hs⟩
  have hone : ∀ w, ((star E w).filter (fun e => x e = true)).card = 1 := by
    intro w
    obtain ⟨l, hl, hs⟩ := hsat w _ (Finset.mem_insert_self _ _)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hl
    rw [Finset.card_eq_one]
    refine ⟨e, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨he, hs⟩, ?_⟩⟩
    intro e' he'
    rw [Finset.mem_filter] at he'
    by_contra hne
    have hmem : ({(e, false), (e', false)} : Clause (Edge E)) ∈ exactOne E w := by
      unfold exactOne
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(e, e'), ?_, rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨he, he'.1⟩, fun h => hne h.symm⟩
    obtain ⟨l2, hl2, hs2⟩ := hsat w _ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl2
    rcases hl2 with rfl | rfl
    · simp at hs2; rw [hs2] at hs; exact absurd hs (by simp)
    · simp at hs2; rw [hs2] at he'; exact absurd he'.2 (by simp)
  let T := (Finset.univ : Finset (Edge E)).filter (fun e => x e = true)
  have hU : T.card = Fintype.card U := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset U)) (f := fun e => e.1.1)
      (by intro _ _; simp)]
    have : ∀ u : U, (T.filter (fun e => e.1.1 = u)).card = 1 := by
      intro u
      rw [← hone (Sum.inl u)]
      congr 1; ext e; simp [T, mem_star', Incident, and_comm]
    simp [this]
  have hV : T.card = Fintype.card V := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset V)) (f := fun e => e.1.2)
      (by intro _ _; simp)]
    have : ∀ v : V, (T.filter (fun e => e.1.2 = v)).card = 1 := by
      intro v
      rw [← hone (Sum.inr v)]
      congr 1; ext e; simp [T, mem_star', Incident, and_comm]
    simp [this]
  exact hUV (hU.symm.trans hV)
end ISS56
open Classical MultiplierAssoc206.Resolution ISS56 in
theorem solution (Δ : ℕ) (Γ ε : ℝ) (hΓ : 1 ≤ Γ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ (U V : Type) [Fintype U] [Fintype V], Fintype.card U = m + 1 → Fintype.card V = m →
      ∀ E : Finset (U × V), MaxDegLE E Δ → IsBoundaryExpander E (ε * m) Γ →
        HasMatchingCoveringV E → (2 : ℝ) ^ (c * m) ≤ (sizeRes (SPM E) : ℝ) := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · refine ⟨1, one_pos, 1, ?_⟩
    intro m hm U V _ _ hU hV E hdeg _ hmatch
    exfalso
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨M, hM, hcov⟩ := hmatch
    obtain ⟨e, heM, hev⟩ := hcov v
    have hmem : (⟨e, hM.1 heM⟩ : Edge E) ∈ star E (Sum.inr v) := (mem_star' E).2 hev
    have := hdeg (Sum.inr v)
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  set C₁ : ℝ := 2 * Δ + 3 * 2 ^ (2 ^ Δ) with hC₁
  set c₂ : ℝ := Γ * ε / (2 * Δ) with hc₂
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hc₂pos : 0 < c₂ := by rw [hc₂]; apply div_pos; nlinarith; linarith
  obtain ⟨c, hc, m₁, H⟩ := theorem_2_1.2 (Δ + 1) C₁ c₂ hc₂pos
  refine ⟨c, hc, max m₁ (⌈2 / ε⌉₊ + 1), ?_⟩
  intro m hm U V _ _ hU hV E hdeg hexp hmatch
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : ⌈2 / ε⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmpos : 1 ≤ m := by omega
  have hεm : 2 ≤ ε * m := by
    have h1 : 2 / ε ≤ ⌈2 / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / ε⌉₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm2
    have h3 : 2 / ε ≤ m := by linarith
    rw [div_le_iff₀ hε] at h3; linarith
  apply H m hm1 (ExtVar E) (SPM E) (unsat E (by omega)) (width_le E Δ hΔ hdeg)
  · have h := numVars_le E Δ hdeg
    rw [hU, hV] at h
    have h' : (numVars (SPM E) : ℝ) ≤ ((m + 1) * Δ + (m + 1 + m) * 2 ^ (2 ^ Δ) : ℕ) := by
      exact_mod_cast h
    push_cast at h'
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    have hpow : (0 : ℝ) ≤ 2 ^ (2 ^ Δ) := by positivity
    rw [hC₁]
    nlinarith
  · intro π hπ
    have h := MultiplierAssoc206.Resolution.Infra.spm_width_lower_bound (by omega) E Δ (ε * m) Γ
      hΓ hεm hdeg hexp hmatch π hπ
    rw [hc₂, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
