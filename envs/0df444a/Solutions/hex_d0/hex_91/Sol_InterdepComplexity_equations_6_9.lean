-- Prove2me | solution 1 for InterdepComplexity.equations_6_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:11:37.103745+00:00
-- url     : https://prove2.me/submissions/a8643cfb-6abc-439f-91fe-ab7e021207f1

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_6b.hex_27.Def_InterdepComplexity_SaP

namespace InterdepComplexity.SaPProof
open InterdepComplexity

theorem eq69 {k : ℕ} (α : ℝ) (hα : 1 ≤ α) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) :
    (∀ s, (ρ 0 s = 1 ∨ ρ 1 s = 1) → ∀ x : ℝ,
      (1 / α ≤ x * ρ 0 s + (1 - x) * ρ 1 s ↔
        (ρ 1 s ≠ 1 → lpV α ρ s ≤ x) ∧ (ρ 0 s ≠ 1 → x ≤ rpV α ρ s))) ∧
    (∀ s, ρ 1 s ≠ 1 → lpV α ρ s ≤ 1) ∧
    (∀ s, ρ 0 s ≠ 1 → 0 ≤ rpV α ρ s) ∧
    (∀ a b, ρ 1 a ≠ 1 → ρ 0 b ≠ 1 →
      (1 / α ≤ conflictF (ρ 1 a) (ρ 0 b) ↔ lpV α ρ a ≤ rpV α ρ b)) := by
  have ha0 : 0 < 1 / α := by positivity
  have ha1 : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; exact hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hmax x
    obtain ⟨p0, q0⟩ := hρ 0 s
    obtain ⟨p1, q1⟩ := hρ 1 s
    rcases hmax with h0 | h1
    · rw [h0]
      by_cases h1 : ρ 1 s = 1
      · rw [h1]
        simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_self, iff_true]
        linarith
      · have hlt : ρ 1 s < 1 := lt_of_le_of_ne q1 h1
        simp only [ne_eq, h1, not_false_eq_true, forall_const, not_true_eq_false,
          IsEmpty.forall_iff, and_true, lpV]
        generalize 1 / α = a at ha0 ha1 ⊢
        rw [div_le_iff₀ (show (0:ℝ) < 1 - ρ 1 s by linarith)]
        constructor <;> intro h <;> nlinarith
    · rw [h1]
      by_cases h0 : ρ 0 s = 1
      · rw [h0]
        simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_self, iff_true]
        linarith
      · have hlt : ρ 0 s < 1 := lt_of_le_of_ne q0 h0
        simp only [ne_eq, h0, not_false_eq_true, forall_const, not_true_eq_false,
          IsEmpty.forall_iff, true_and, rpV]
        generalize 1 / α = a at ha0 ha1 ⊢
        rw [le_div_iff₀ (show (0:ℝ) < 1 - ρ 0 s by linarith)]
        constructor <;> intro h <;> nlinarith
  · intro s h1
    have hlt : ρ 1 s < 1 := lt_of_le_of_ne (hρ 1 s).2 h1
    unfold lpV
    rw [div_le_one (show (0:ℝ) < 1 - ρ 1 s by linarith)]
    linarith
  · intro s h0
    have hlt : ρ 0 s < 1 := lt_of_le_of_ne (hρ 0 s).2 h0
    unfold rpV
    apply div_nonneg <;> linarith
  · intro a b ha hb
    have hu : ρ 1 a < 1 := lt_of_le_of_ne (hρ 1 a).2 ha
    have hv : ρ 0 b < 1 := lt_of_le_of_ne (hρ 0 b).2 hb
    have hu0 := (hρ 1 a).1
    have hv0 := (hρ 0 b).1
    unfold conflictF lpV rpV
    rw [if_neg (fun h => ha h.1)]
    rw [le_div_iff_of_neg (show ρ 1 a + ρ 0 b - 2 < 0 by linarith)]
    generalize 1 / α = e at ha0 ha1 ⊢
    rw [
      div_le_div_iff₀ (show (0:ℝ) < 1 - ρ 1 a by linarith) (show (0:ℝ) < 1 - ρ 0 b by linarith)]
    constructor <;> intro h <;> nlinarith

/-- Facts about the value ratios of two agents. -/
theorem vr_facts {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (hv : ∀ i s, 0 < v i s) :
    (∀ i s, 0 < valueRatios v i s ∧ valueRatios v i s ≤ 1) ∧
    (∀ s, valueRatios v 0 s = 1 ∨ valueRatios v 1 s = 1) := by
  have hbdd : ∀ s, BddAbove (Set.range fun j => v j s) := fun s => (Set.finite_range _).bddAbove
  have hle : ∀ i s, v i s ≤ ⨆ j, v j s := fun i s => le_ciSup (hbdd s) i
  refine ⟨fun i s => ⟨?_, ?_⟩, fun s => ?_⟩
  · unfold valueRatios
    exact div_pos (hv i s) (lt_of_lt_of_le (hv i s) (hle i s))
  · unfold valueRatios
    rw [div_le_one (lt_of_lt_of_le (hv i s) (hle i s))]
    exact hle i s
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => v j s)
    have hM : 0 < ⨆ j, v j s := lt_of_lt_of_le (hv 0 s) (hle 0 s)
    fin_cases j
    · left; unfold valueRatios; rw [← hj]; exact div_self (ne_of_gt (hv 0 s))
    · right; unfold valueRatios; rw [← hj]; exact div_self (ne_of_gt (hv 1 s))

section sap
variable {k : ℕ} (α : ℝ) (ρ : Fin 2 → Profile 2 k → ℝ) (σ : SignalOrders 2 k)

/-- The term of the supremum in eq. (11). -/
noncomputable def gV (c : Profile 2 k) : ℝ := if ρ 1 c = 1 then 0 else max 0 (lpV α ρ c)

theorem sapV_eq (s : Profile 2 k) :
    sapV α ρ σ s = ⨆ c : {c : Profile 2 k // c = s ∨ Prec σ c s}, gV α ρ c.1 := rfl

instance (s : Profile 2 k) : Nonempty {c : Profile 2 k // c = s ∨ Prec σ c s} :=
  ⟨⟨s, Or.inl rfl⟩⟩

theorem sap_bdd (s : Profile 2 k) :
    BddAbove (Set.range fun c : {c : Profile 2 k // c = s ∨ Prec σ c s} => gV α ρ c.1) :=
  (Set.finite_range _).bddAbove

theorem le_sapV (s c : Profile 2 k) (hc : c = s ∨ Prec σ c s) : gV α ρ c ≤ sapV α ρ σ s := by
  rw [sapV_eq]
  exact le_ciSup (f := fun c : {c : Profile 2 k // c = s ∨ Prec σ c s} => gV α ρ c.1)
    (sap_bdd α ρ σ s) ⟨c, hc⟩

theorem sapV_le (s : Profile 2 k) (B : ℝ) (h : ∀ c, (c = s ∨ Prec σ c s) → gV α ρ c ≤ B) :
    sapV α ρ σ s ≤ B := by
  rw [sapV_eq]
  exact ciSup_le fun c => h c.1 c.2

theorem sapV_mono {a b : Profile 2 k} (hab : arc σ a b) : sapV α ρ σ a ≤ sapV α ρ σ b := by
  apply sapV_le
  intro c hc
  apply le_sapV
  by_cases hcb : c = b
  · exact Or.inl hcb
  · right
    refine ⟨?_, hcb⟩
    rcases hc with rfl | hc
    · exact Relation.TransGen.single hab
    · exact Relation.TransGen.tail hc.1 hab

end sap

theorem eq11 {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (hv : ∀ i s, 0 < v i s)
    (α : ℝ) (hα : 1 ≤ α)
    (hno : ∀ a b, ¬ IsValueConflictPair (valueRatios v) (valueOrders v) α a b) :
    sapAlloc α (valueRatios v) (valueOrders v) ∈ truthfulPolytope (valueOrders v) ∧
    ratioV (valueRatios v) (sapAlloc α (valueRatios v) (valueOrders v)) ≤ α := by
  set ρ := valueRatios v with hρdef
  set σ := valueOrders v with hσdef
  obtain ⟨hρ, hmax⟩ := vr_facts v hv
  obtain ⟨h68, hlp1, hrp0, h9⟩ := eq69 α hα ρ hρ
  have ha0 : 0 < 1 / α := by positivity
  have ha1 : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; exact hα
  have hg0 : ∀ c, 0 ≤ gV α ρ c := by
    intro c; unfold gV; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hg1 : ∀ c, gV α ρ c ≤ 1 := by
    intro c; unfold gV; split_ifs with h
    · norm_num
    · exact max_le (by norm_num) (hlp1 c h)
  have hs0 : ∀ s, 0 ≤ sapV α ρ σ s := fun s =>
    (hg0 s).trans (le_sapV α ρ σ s s (Or.inl rfl))
  have hs1 : ∀ s, sapV α ρ σ s ≤ 1 := fun s => sapV_le α ρ σ s 1 (fun c _ => hg1 c)
  have hx0 : ∀ s, sapAlloc α ρ σ 0 s = sapV α ρ σ s := fun s => by simp [sapAlloc]
  have hx1 : ∀ s, sapAlloc α ρ σ 1 s = 1 - sapV α ρ σ s := fun s => by simp [sapAlloc]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i s
    fin_cases i
    · show 0 ≤ sapAlloc α ρ σ 0 s
      rw [hx0]; exact hs0 s
    · show 0 ≤ sapAlloc α ρ σ 1 s
      rw [hx1]; linarith [hs1 s]
  · intro s
    rw [Fin.sum_univ_two, hx0, hx1]; ring
  · intro i r t t' h
    fin_cases i
    · show sapAlloc α ρ σ 0 (join 0 t r) ≤ sapAlloc α ρ σ 0 (join 0 t' r)
      rw [hx0, hx0]
      exact sapV_mono α ρ σ (Or.inl ⟨r, t, t', h, rfl, rfl⟩)
    · show sapAlloc α ρ σ 1 (join 1 t r) ≤ sapAlloc α ρ σ 1 (join 1 t' r)
      rw [hx1, hx1]
      have := sapV_mono α ρ σ (a := join 1 t' r) (b := join 1 t r) (Or.inr ⟨r, t, t', h, rfl, rfl⟩)
      linarith
  · unfold ratioV
    refine Real.iSup_le (fun s => ?_) (by linarith)
    rw [Fin.sum_univ_two, hx0, hx1]
    have hint : 1 / α ≤ sapV α ρ σ s * ρ 0 s + (1 - sapV α ρ σ s) * ρ 1 s := by
      rw [h68 s (hmax s)]
      constructor
      · intro h1
        have := le_sapV α ρ σ s s (Or.inl rfl)
        unfold gV at this
        rw [if_neg h1] at this
        exact (le_max_right _ _).trans this
      · intro h0
        apply sapV_le
        intro c hc
        unfold gV
        split_ifs with hc1
        · exact hrp0 s h0
        · refine max_le (hrp0 s h0) ?_
          rcases hc with rfl | hc
          · exfalso; rcases hmax c with h | h
            · exact h0 h
            · exact hc1 h
          · have hnc := hno c s
            unfold IsValueConflictPair at hnc
            push Not at hnc
            have hle := hnc hc
            have hu : ρ 1 c < 1 := lt_of_le_of_ne (hρ 1 c).2 hc1
            have hv' : ρ 0 s < 1 := lt_of_le_of_ne (hρ 0 s).2 h0
            have hfpos : 0 < conflictF (ρ 1 c) (ρ 0 s) := by
              unfold conflictF
              rw [if_neg (fun h => hc1 h.1)]
              apply div_pos_of_neg_of_neg
              · nlinarith [(hρ 1 c).1, (hρ 0 s).1]
              · linarith
            have : 1 / α ≤ conflictF (ρ 1 c) (ρ 0 s) := by
              rw [one_div_le (by linarith) hfpos]; exact hle
            exact (h9 c s hc1 h0).1 this
    have hpos : 0 < sapV α ρ σ s * ρ 0 s + (1 - sapV α ρ σ s) * ρ 1 s := lt_of_lt_of_le ha0 hint
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ (by linarith)] at hint
    linarith

end InterdepComplexity.SaPProof

open InterdepComplexity in
theorem solution {k : ℕ} (α : ℝ) (hα : 1 ≤ α) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : ∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) :
    (∀ s, (ρ 0 s = 1 ∨ ρ 1 s = 1) → ∀ x : ℝ,
      (1 / α ≤ x * ρ 0 s + (1 - x) * ρ 1 s ↔
        (ρ 1 s ≠ 1 → lpV α ρ s ≤ x) ∧ (ρ 0 s ≠ 1 → x ≤ rpV α ρ s))) ∧
    (∀ s, ρ 1 s ≠ 1 → lpV α ρ s ≤ 1) ∧
    (∀ s, ρ 0 s ≠ 1 → 0 ≤ rpV α ρ s) ∧
    (∀ a b, ρ 1 a ≠ 1 → ρ 0 b ≠ 1 →
      (1 / α ≤ conflictF (ρ 1 a) (ρ 0 b) ↔ lpV α ρ a ≤ rpV α ρ b)) :=
  InterdepComplexity.SaPProof.eq69 α hα ρ hρ
