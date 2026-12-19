-- Prove2me | solution 1 for RobustTechReg.stopLevel_ae_modification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:03:02.068878+00:00
-- url     : https://prove2.me/submissions/61985e9c-c298-405c-a724-85cf28c4a9f4

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false

open MeasureTheory Filter Topology Set

namespace RobustTechReg

namespace Mod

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

/-- **Modification of stopping levels.** Let `F` be a right-continuous filtration indexed by the
technology space, and let `τ` be a random level such that, for every level `l`, the event
`{τ ≤ l}` agrees `P`-a.s. with an `F_l`-measurable event. Then `τ` agrees a.s. with an
`F`-stopping level. -/
theorem exists_stop_ae_eq {Ω : Type*} [m0 : MeasurableSpace Ω] (F : Filtration L.Lvl m0)
    (hF : IsRightContinuous F) (P : Measure Ω) (τ : Ω → L.Lvl)
    (hτ : ∀ l : L.Lvl, ∃ A : Set Ω, MeasurableSet[F l] A ∧ {ω | τ ω ≤ l} =ᵐ[P] A) :
    ∃ τ' : Ω → L.Lvl, IsStopLevel F τ' ∧ τ' =ᵐ[P] τ := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_rightDense L
  choose A hAm hAe using hτ
  set B : L.Lvl → Set Ω := fun d => ⋃ d' ∈ D, ⋃ (_ : d' ≤ d), A d' with hBdef
  have hBm : ∀ d, MeasurableSet[F d] (B d) := fun d =>
    MeasurableSet.biUnion hDc fun d' _ => MeasurableSet.iUnion fun h => F.mono h _ (hAm d')
  set topL : L.Lvl := ⟨L.top, topMem L⟩
  set Sx : Ω → Set ℝ := fun ω => {x | ∃ d ∈ D, ω ∈ B d ∧ (d : ℝ) = x} with hSx
  have hbdd : ∀ ω, BddBelow (Sx ω) := fun ω =>
    ⟨0, by rintro x ⟨d, -, -, rfl⟩; exact L.nonneg d.2⟩
  have hsub : ∀ ω, Sx ω ⊆ L.carrier := by rintro ω x ⟨d, -, -, rfl⟩; exact d.2
  have hmem : ∀ ω, (Sx ω).Nonempty → sInf (Sx ω) ∈ L.carrier := fun ω hne =>
    closure_minimal (hsub ω) L.isCompact.isClosed (csInf_mem_closure hne (hbdd ω))
  set τ' : Ω → L.Lvl := fun ω =>
    if h : (Sx ω).Nonempty then ⟨sInf (Sx ω), hmem ω h⟩ else topL with hτ'
  have hlt : ∀ ω (t : ℝ), t ≤ L.top →
      ((τ' ω : ℝ) < t ↔ ∃ d ∈ D, ω ∈ B d ∧ (d : ℝ) < t) := by
    intro ω t ht
    by_cases h : (Sx ω).Nonempty
    · have e : (τ' ω : ℝ) = sInf (Sx ω) := by simp only [τ', dif_pos h]
      rw [e, csInf_lt_iff (hbdd ω) h]
      constructor
      · rintro ⟨x, ⟨d, hd, hB, rfl⟩, hx⟩; exact ⟨d, hd, hB, hx⟩
      · rintro ⟨d, hd, hB, hx⟩; exact ⟨d, ⟨d, hd, hB, rfl⟩, hx⟩
    · have e : (τ' ω : ℝ) = L.top := by simp only [τ', dif_neg h]; rfl
      rw [e]
      constructor
      · intro h'; exact absurd ht (not_le.2 h')
      · rintro ⟨d, hd, hB, -⟩; exact absurd ⟨_, ⟨d, hd, hB, rfl⟩⟩ h
  refine ⟨τ', ?_, ?_⟩
  · -- stopping property
    intro i
    have hset : {ω | ((τ' ω : L.Lvl) : WithTop L.Lvl) ≤ (i : WithTop L.Lvl)} =
        {ω | τ' ω ≤ i} := by ext ω; simp
    rw [hset]
    by_cases hi : (i : ℝ) = L.top
    · have : {ω | τ' ω ≤ i} = univ := by
        ext ω
        simp only [mem_setOf_eq, mem_univ, iff_true]
        show (τ' ω : ℝ) ≤ i
        rw [hi]; exact le_top' (τ' ω).2
      rw [this]; exact MeasurableSet.univ
    have hi' : (i : ℝ) < L.top := lt_of_le_of_ne (le_top' i.2) hi
    refine hF i _ ?_
    refine MeasurableSpace.measurableSet_iInf.2 fun ε => MeasurableSpace.measurableSet_iInf.2
      fun hε => ?_
    set δ := min ε (L.top - i) with hδ
    have hδp : 0 < δ := lt_min hε (sub_pos.2 hi')
    set t : ℕ → ℝ := fun n => (i : ℝ) + δ / ((n : ℝ) + 2) with ht
    have htpos : ∀ n : ℕ, 0 < δ / ((n : ℝ) + 2) := fun n => div_pos hδp (by positivity)
    have htle : ∀ n : ℕ, δ / ((n : ℝ) + 2) ≤ δ / 2 := fun n =>
      div_le_div_of_nonneg_left hδp.le (by norm_num) (by have := n.cast_nonneg (α := ℝ); linarith)
    have httop : ∀ n, t n ≤ L.top := fun n => by
      have := htle n; have : δ ≤ L.top - i := min_le_right _ _
      simp only [t]; linarith
    have hteps : ∀ n, t n < (i : ℝ) + ε := fun n => by
      have := htle n; have : δ ≤ ε := min_le_left _ _
      simp only [t]; linarith
    have heq : {ω | τ' ω ≤ i} = ⋂ n : ℕ, {ω | (τ' ω : ℝ) < t n} := by
      ext ω
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · intro h n
        have : (τ' ω : ℝ) ≤ i := h
        have := htpos n; simp only [t]; linarith
      · intro h
        show (τ' ω : ℝ) ≤ i
        by_contra hc
        push_neg at hc
        obtain ⟨n, hn⟩ := exists_nat_gt (δ / ((τ' ω : ℝ) - i))
        have hc' : 0 < (τ' ω : ℝ) - i := sub_pos.2 hc
        have h1 : δ / ((n : ℝ) + 2) < (τ' ω : ℝ) - i := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hc'] at hn
          nlinarith
        have := h n
        simp only [t] at this
        linarith
    rw [heq]
    refine MeasurableSet.iInter fun n => ?_
    have hU : {ω | (τ' ω : ℝ) < t n} = ⋃ d ∈ D, ⋃ (_ : (d : ℝ) < t n), B d := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, exists_prop]
      rw [hlt ω (t n) (httop n)]
      constructor
      · rintro ⟨d, hd, hB, hlt⟩; exact ⟨d, hd, hlt, hB⟩
      · rintro ⟨d, hd, hlt, hB⟩; exact ⟨d, hd, hB, hlt⟩
    rw [hU]
    refine MeasurableSet.biUnion hDc fun d _ => MeasurableSet.iUnion fun hdt => ?_
    by_cases hid : i ≤ d
    · refine (le_iSup₂ (f := fun (l' : L.Lvl) (_ : i ≤ l' ∧ (l' : ℝ) < i + ε) => F l') d
        ⟨hid, hdt.trans (hteps n)⟩) _ (hBm d)
    · have hdi : d ≤ i := (not_le.1 hid).le
      refine (le_iSup₂ (f := fun (l' : L.Lvl) (_ : i ≤ l' ∧ (l' : ℝ) < i + ε) => F l') i
        ⟨le_rfl, by linarith⟩) _ (F.mono hdi _ (hBm d))
  · -- a.e. equality
    have hN : ∀ᵐ ω ∂P, ∀ d ∈ D, (ω ∈ {ω | τ ω ≤ d} ↔ ω ∈ A d) :=
      (ae_ball_iff hDc).2 fun d _ => (hAe d).mem_iff
    filter_upwards [hN] with ω hω
    have hBiff : ∀ d ∈ D, (ω ∈ B d ↔ τ ω ≤ d) := by
      intro d hd
      simp only [B, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨d', hd', hle, hA⟩; exact ((hω d' hd').2 hA).trans hle
      · intro h; exact ⟨d, hd, le_rfl, (hω d hd).1 h⟩
    obtain ⟨d0, hd0, hd0le, -⟩ := hD (τ ω) 1 one_pos
    have hne : (Sx ω).Nonempty := ⟨d0, d0, hd0, (hBiff d0 hd0).2 hd0le, rfl⟩
    apply Subtype.ext
    show (τ' ω : ℝ) = τ ω
    have e : (τ' ω : ℝ) = sInf (Sx ω) := by simp only [τ', dif_pos hne]
    rw [e]
    apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨d, hd, hle, hlt'⟩ := hD (τ ω) ε hε
      exact (csInf_le (hbdd ω) ⟨d, hd, (hBiff d hd).2 hle, rfl⟩).trans_lt hlt'
    · refine le_csInf hne ?_
      rintro x ⟨d, hd, hB, rfl⟩
      exact (hBiff d hd).1 hB

end Mod

end RobustTechReg

open RobustTechReg in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (hF : IsRightContinuous F) (P : Measure Ω)
    (τ : Ω → L.Lvl)
    (hτ : ∀ l : L.Lvl, ∃ A : Set Ω, MeasurableSet[F l] A ∧ {ω | τ ω ≤ l} =ᵐ[P] A) :
    ∃ τ' : Ω → L.Lvl, IsStopLevel F τ' ∧ τ' =ᵐ[P] τ :=
  Mod.exists_stop_ae_eq F hF P τ hτ
