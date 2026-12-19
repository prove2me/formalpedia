-- Prove2me | solution 1 for RobustTechReg.lt_mem_stopSigma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:41:54.06716+00:00
-- url     : https://prove2.me/submissions/2bedbdba-d4b4-413c-b1b4-69e6ff818ef5

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace LtSig

variable {L : TechSpace}

lemma topMem (L : TechSpace) : L.top ∈ L.carrier := L.isCompact.sSup_mem L.nonempty

lemma le_top' {l : ℝ} (hl : l ∈ L.carrier) : l ≤ L.top := le_csSup L.isCompact.bddAbove hl

/-- A countable set of levels that is dense from the right. -/
lemma exists_rightDense (L : TechSpace) :
    ∃ D : Set L.Lvl, D.Countable ∧
      ∀ l : L.Lvl, ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, l ≤ d ∧ (d : ℝ) < l + ε := by
  rcases L.discrete_or_continuous with hfin | ⟨a, b, hab, hL⟩
  · haveI : Finite L.Lvl := hfin.to_subtype
    exact ⟨univ, countable_univ, fun l ε hε => ⟨l, mem_univ _, le_rfl, by linarith⟩⟩
  · have htop : L.top = b := by
      unfold TechSpace.top; rw [hL]; exact csSup_Icc hab
    set topL : L.Lvl := ⟨L.top, topMem L⟩
    refine ⟨(Subtype.val ⁻¹' range ((↑) : ℚ → ℝ)) ∪ {topL}, ?_, ?_⟩
    · exact ((countable_range _).preimage Subtype.val_injective).union (countable_singleton _)
    · intro l ε hε
      have hl : (l : ℝ) ∈ Icc a b := by rw [← hL]; exact l.2
      rcases (le_top' l.2).lt_or_eq with hlt | heq
      · rw [htop] at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : (l : ℝ) < l + ε) hlt)
        have hqL : (q : ℝ) ∈ L.carrier := by
          rw [hL]; exact ⟨hl.1.trans hq1.le, (hq2.trans_le (min_le_right _ _)).le⟩
        refine ⟨⟨q, hqL⟩, Or.inl ⟨q, rfl⟩, hq1.le, ?_⟩
        exact hq2.trans_le (min_le_left _ _)
      · refine ⟨topL, Or.inr rfl, le_top' l.2, ?_⟩
        show L.top < l + ε
        rw [← heq]; linarith

lemma stop_le_set {Ω : Type*} [m0 : MeasurableSpace Ω] (G : Filtration L.Lvl m0)
    {ℓ : Ω → L.Lvl} (hℓ : IsStopLevel G ℓ) (d : L.Lvl) :
    MeasurableSet[G d] {ω | ℓ ω ≤ d} := by
  have h := hℓ d
  have e : {ω | ℓ ω ≤ d} = {ω | ((ℓ ω : L.Lvl) : WithTop L.Lvl) ≤ (d : WithTop L.Lvl)} := by
    ext ω; simp only [mem_setOf_eq, WithTop.coe_le_coe]
  rw [e]; exact h

end LtSig
end RobustTechReg

open RobustTechReg RobustTechReg.LtSig in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (G : Filtration L.Lvl ‹MeasurableSpace Ω›) (τ s : Ω → L.Lvl)
    (hτ : IsStopLevel G τ) (hs : IsStopLevel G s) :
    MeasurableSet[stopSigma G τ] {ω | τ ω < s ω} := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_rightDense L
  have key : ∀ i : L.Lvl, MeasurableSet[G i] ({ω | τ ω < s ω} ∩ {ω | τ ω ≤ i}) := by
    intro i
    have heq : {ω | τ ω < s ω} ∩ {ω | τ ω ≤ i} =
        (⋃ q ∈ D, ⋃ (_ : q ≤ i), ({ω | τ ω ≤ q} ∩ {ω | s ω ≤ q}ᶜ)) ∪
          ({ω | τ ω ≤ i} ∩ {ω | s ω ≤ i}ᶜ) := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, mem_union, mem_iUnion, mem_compl_iff, not_le,
        exists_prop]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hsi : i < s ω
        · exact Or.inr ⟨h2, hsi⟩
        · push_neg at hsi
          have h1' : (τ ω : ℝ) < s ω := h1
          obtain ⟨q, hq, hτq, hqs⟩ := hD (τ ω) ((s ω : ℝ) - τ ω) (sub_pos.2 h1')
          have hqs' : q < s ω := by show (q : ℝ) < s ω; linarith
          exact Or.inl ⟨q, hq, hqs'.le.trans hsi, hτq, hqs'⟩
      · rintro (⟨q, hq, hqi, hτq, hqs⟩ | ⟨h2, hsi⟩)
        · exact ⟨lt_of_le_of_lt hτq hqs, hτq.trans hqi⟩
        · exact ⟨lt_of_le_of_lt h2 hsi, h2⟩
    rw [heq]
    refine MeasurableSet.union ?_ ?_
    · refine MeasurableSet.biUnion hDc fun q _ => MeasurableSet.iUnion fun hqi => ?_
      exact G.mono hqi _ ((stop_le_set G hτ q).inter (stop_le_set G hs q).compl)
    · exact (stop_le_set G hτ i).inter (stop_le_set G hs i).compl
  refine MeasurableSpace.measurableSet_generateFrom ⟨?_, key⟩
  set topL : L.Lvl := ⟨L.top, topMem L⟩
  have : {ω | τ ω < s ω} = {ω | τ ω < s ω} ∩ {ω | τ ω ≤ topL} := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, iff_self_and]
    intro _
    exact le_top' (τ ω).2
  rw [this]
  exact (le_iSup (fun t => G t) topL : G topL ≤ ⨆ t, G t) _ (key topL)

