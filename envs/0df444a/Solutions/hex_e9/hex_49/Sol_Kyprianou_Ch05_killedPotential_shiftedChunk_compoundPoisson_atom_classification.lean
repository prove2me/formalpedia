-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotential_shiftedChunk_compoundPoisson_atom_classification
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-27T07:56:32.743842+00:00
-- url     : https://prove2.me/submissions/2bc552ca-bb1a-4531-b5bf-8ca863609f65

import Mathlib
import Theorems.hex_66.hex_f0.Thm_PhysMeasureBasis_countable_atoms
import Mathlib.MeasureTheory.Group.Convolution
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_74.hex_7d.Def_levy_foundations_jumpCount
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Finite-sum atom step: if the sum of the first `k` marks takes the value
`z` with positive probability, then `z` is a finite sum of atoms of the mark
law. Induction on `k`; the step uses independence of the first `k` marks from
the `(k+1)`-st mark and the product-measure section argument over the
countable atom set of the mark law. -/
private lemma sum_atom_aux
    {Omega : Type} [MeasurableSpace Omega]
    (μ : Measure Omega) [IsProbabilityMeasure μ]
    (τ Y : ℕ → Omega → Real) (r : NNReal) (ν' : Measure Real) [IsProbabilityMeasure ν']
    (hd : LevyFoundations.IsCompoundPoissonDriver τ Y r ν' μ) :
    ∀ (k : ℕ) (z : Real),
      μ {ω : Omega | ∑ i ∈ Finset.range k, Y i ω = z} ≠ 0 →
      ∃ l : List Real, (∀ y ∈ l, ν' {y} ≠ 0) ∧ z = l.sum := by
  intro k
  induction k with
  | zero =>
    intro z hz
    have hz0 : z = 0 := by
      by_contra hzne
      apply hz
      have hset : {ω : Omega | ∑ i ∈ Finset.range 0, Y i ω = z} = (∅ : Set Omega) := by
        ext ω
        simp only [Finset.sum_range_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false,
          iff_false]
        exact fun h => hzne h.symm
      rw [hset, measure_empty]
    exact ⟨[], by simp, by simp [hz0]⟩
  | succ k ih =>
    intro z hz
    have hYk : Measurable (Y k) := hd.measurable_mark k
    have hSk : Measurable (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω) :=
      Finset.measurable_sum _ (fun i _ => hd.measurable_mark i)
    haveI : IsProbabilityMeasure (μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)) :=
      Measure.isProbabilityMeasure_map hSk.aemeasurable
    -- Independence of the first `k` marks from the `k`-th mark, extracted
    -- from the joint independence of the whole driver family.
    have hIndep : IndepFun (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω) (Y k) μ := by
      have hmeas : ∀ i : ℕ ⊕ ℕ, Measurable (Sum.elim τ Y i) := by
        intro i
        cases i with
        | inl j => simpa using hd.measurable_interarrival j
        | inr j => simpa using hd.measurable_mark j
      have hfin := hd.indep.indepFun_finset ((Finset.range k).image Sum.inr) {Sum.inr k}
        (by
          rw [Finset.disjoint_singleton_right, Finset.mem_image]
          rintro ⟨i, hi, hEq⟩
          rw [Finset.mem_range] at hi
          have hii : i = k := Sum.inr.inj hEq
          omega)
        hmeas
      have hcomp := hfin.comp
        (φ := fun v : (↥((Finset.range k).image Sum.inr) → Real) => ∑ i, v i)
        (ψ := fun v : (↥({Sum.inr k} : Finset (ℕ ⊕ ℕ)) → Real) =>
          v ⟨Sum.inr k, Finset.mem_singleton_self _⟩)
        (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
        (measurable_pi_apply _
          : Measurable (fun v : (↥({Sum.inr k} : Finset (ℕ ⊕ ℕ)) → Real) =>
              v ⟨Sum.inr k, Finset.mem_singleton_self _⟩))
      have e1 : (fun v : (↥((Finset.range k).image Sum.inr) → Real) => ∑ i, v i) ∘
            (fun a (i : ↥((Finset.range k).image Sum.inr)) => Sum.elim τ Y i.1 a)
          = fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω := by
        funext ω
        simp only [Function.comp_apply, Finset.univ_eq_attach]
        refine (Finset.sum_attach _ (fun x : ℕ ⊕ ℕ => Sum.elim τ Y x ω)).trans ?_
        refine (Finset.sum_image (fun i _ j _ h => Sum.inr.inj h)).trans ?_
        exact Finset.sum_congr rfl (fun i _ => rfl)
      have e2 : (fun v : (↥({Sum.inr k} : Finset (ℕ ⊕ ℕ)) → Real) =>
            v ⟨Sum.inr k, Finset.mem_singleton_self _⟩) ∘
            (fun a (i : ↥({Sum.inr k} : Finset (ℕ ⊕ ℕ))) => Sum.elim τ Y i.1 a)
          = Y k := by
        funext ω
        rfl
      rwa [e1, e2] at hcomp
    -- The pair law is the product of the partial-sum law with the mark law.
    have hprod : μ.map (fun ω : Omega => ((∑ i ∈ Finset.range k, Y i ω), Y k ω))
        = (μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)).prod ν' := by
      have h := (indepFun_iff_map_prod_eq_prod_map_map hSk.aemeasurable
        hYk.aemeasurable).mp hIndep
      rwa [(hd.law_mark k).map_eq] at h
    have hB : ({y : Real | ν' {y} ≠ 0}).Countable := PhysMeasureBasis.countable_atoms ν'
    have hBmeas : MeasurableSet {y : Real | ν' {y} ≠ 0} := hB.measurableSet
    -- The diagonal set `Az` and its product measure.
    have hAz_meas : MeasurableSet {p : Real × Real | p.1 + p.2 = z} := by
      have he : {p : Real × Real | p.1 + p.2 = z}
          = (fun p : Real × Real => p.1 + p.2) ⁻¹' {z} := by
        ext p
        simp
      rw [he]
      exact (measurableSet_singleton _).preimage (measurable_fst.add measurable_snd)
    have hz2 : ((μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)).prod ν')
        {p : Real × Real | p.1 + p.2 = z} ≠ 0 := by
      have hset : {ω : Omega | ∑ i ∈ Finset.range (k + 1), Y i ω = z}
          = (fun ω : Omega => ((∑ i ∈ Finset.range k, Y i ω), Y k ω)) ⁻¹'
            {p : Real × Real | p.1 + p.2 = z} := by
        ext ω
        simp only [Finset.sum_range_succ, Set.mem_preimage, Set.mem_setOf_eq]
      have hmap : μ ((fun ω : Omega => ((∑ i ∈ Finset.range k, Y i ω), Y k ω)) ⁻¹'
            {p : Real × Real | p.1 + p.2 = z})
          = ((μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)).prod ν')
            {p : Real × Real | p.1 + p.2 = z} := by
        rw [← hprod, Measure.map_apply (hSk.prodMk hYk) hAz_meas]
      rwa [hset, hmap] at hz
    -- Split `Az` according to whether the second coordinate is an atom of `ν'`.
    have hsplit : {p : Real × Real | p.1 + p.2 = z}
        = ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}))
          ∪ ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}ᶜ)) := by
      rw [← Set.inter_union_distrib_left, ← Set.prod_union, Set.union_compl_self,
        Set.univ_prod_univ, Set.inter_univ]
    have hAz1_meas : MeasurableSet
        ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0})) :=
      hAz_meas.inter (MeasurableSet.univ.prod hBmeas)
    have hAz2_meas : MeasurableSet
        ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}ᶜ)) :=
      hAz_meas.inter (MeasurableSet.univ.prod hBmeas.compl)
    have hdisj : Disjoint
        ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}))
        ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}ᶜ)) := by
      rw [Set.disjoint_left]
      rintro p ⟨-, hpB⟩ ⟨-, hpBc⟩
      exact hpBc.2 hpB.2
    -- The non-atom piece is null: every vertical section is either empty or
    -- a singleton of `ν'`-measure zero.
    have hAz2_null : ((μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)).prod ν')
        ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}ᶜ)) = 0 := by
      rw [Measure.prod_apply hAz2_meas]
      have hsec : ∀ w : Real, ν' (Prod.mk w ⁻¹'
          ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}ᶜ))) = 0 := by
        intro w
        by_cases hw : z - w ∈ {y : Real | ν' {y} ≠ 0}
        · have hempty : Prod.mk w ⁻¹'
              ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}ᶜ))
              = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
              true_and, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨h1, h2⟩
            apply h2
            have hy : y = z - w := by rw [← h1]; ring
            rw [hy]; exact hw
          rw [hempty, measure_empty]
        · have hsub : Prod.mk w ⁻¹'
              ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}ᶜ))
              ⊆ {z - w} := by
            intro y hy
            simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq] at hy
            simp only [Set.mem_singleton_iff]
            rw [← hy.1]; ring
          have hzw : ν' {z - w} = 0 := not_ne_iff.mp (by simpa using hw)
          exact le_antisymm ((measure_mono hsub).trans hzw.le) zero_le
      simp only [hsec, MeasureTheory.lintegral_zero]
    have hAz1_ne : ((μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)).prod ν')
        ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0})) ≠ 0 := by
      intro h0
      apply hz2
      rw [hsplit, measure_union hdisj hAz2_meas, h0, hAz2_null, add_zero]
    -- Some rectangle over an atom of `ν'` carries positive product measure.
    obtain ⟨y₀, hy₀B, hy₀rect⟩ : ∃ y₀ ∈ {y : Real | ν' {y} ≠ 0},
        ((μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)).prod ν')
          ({z - y₀} ×ˢ {y₀}) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hAz1_ne
      have hsub : ({p : Real × Real | p.1 + p.2 = z} ∩ (Set.univ ×ˢ {y : Real | ν' {y} ≠ 0}))
          ⊆ ⋃ y ∈ {y : Real | ν' {y} ≠ 0}, ({z - y} ×ˢ {y}) := by
        intro p hp
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
          Set.mem_setOf_eq] at hp
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
        refine ⟨p.2, hp.2, ?_, rfl⟩
        rw [← hp.1]; ring
      refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
      refine (measure_biUnion_le _ hB _).trans (le_of_eq ?_)
      have hterm : ∀ y : {y : Real | ν' {y} ≠ 0},
          ((μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)).prod ν')
            ({z - (y : Real)} ×ˢ {(y : Real)}) = 0 :=
        fun y => hcon y y.2
      simp only [hterm, tsum_zero]
    rw [Measure.prod_prod] at hy₀rect
    have hμk_ne : (μ.map (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω)) {z - y₀} ≠ 0 := by
      intro h0
      apply hy₀rect
      rw [h0, zero_mul]
    have hIH : μ {ω : Omega | ∑ i ∈ Finset.range k, Y i ω = z - y₀} ≠ 0 := by
      intro h0
      apply hμk_ne
      rw [Measure.map_apply hSk (measurableSet_singleton _)]
      have hpre : (fun ω : Omega => ∑ i ∈ Finset.range k, Y i ω) ⁻¹' {z - y₀}
          = {ω : Omega | ∑ i ∈ Finset.range k, Y i ω = z - y₀} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
      rwa [hpre]
    obtain ⟨l, hl, hlsum⟩ := ih (z - y₀) hIH
    refine ⟨l ++ [y₀], ?_, ?_⟩
    · intro y hy
      rw [List.mem_append, List.mem_singleton] at hy
      cases hy with
      | inl h => exact hl y h
      | inr h => rw [h]; exact hy₀B
    · rw [List.sum_append, List.sum_singleton, ← hlsum, sub_add_cancel]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (μ : Measure Omega) [IsProbabilityMeasure μ]
    (τ Y : ℕ → Omega → Real) (r : NNReal) (ν' : Measure Real) [IsProbabilityMeasure ν']
    (hd : LevyFoundations.IsCompoundPoissonDriver τ Y r ν' μ)
    (b : Real) (t : NNReal) (x : Real)
    (hx : μ {omega : Omega | LevyFoundations.compoundPoisson b τ Y (t : Real) omega = x} ≠ 0) :
    ∃ l : List Real, (∀ y ∈ l, ν' {y} ≠ 0) ∧ x = b * (t : Real) + l.sum := by
  have hCP : ∀ ω : Omega, LevyFoundations.compoundPoisson b τ Y (t : Real) ω
      = b * (t : Real) + ∑ i ∈ Finset.range
          (LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n ω) (t : Real)),
          Y i ω := by
    intro ω
    simp only [LevyFoundations.compoundPoisson, LevyFoundations.piecewisePath, zero_add]
  have hdecomp : {ω : Omega | LevyFoundations.compoundPoisson b τ Y (t : Real) ω = x}
      = ⋃ n : ℕ, {ω : Omega |
          LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n ω) (t : Real) = n
          ∧ ∑ i ∈ Finset.range n, Y i ω = x - b * (t : Real)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hω
      refine ⟨LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n ω) (t : Real),
        rfl, ?_⟩
      rw [hCP ω] at hω
      rw [← hω]; ring
    · rintro ⟨n, hn, hs⟩
      rw [hCP ω, hn, hs]; ring
  obtain ⟨n, hnE⟩ : ∃ n : ℕ, μ {ω : Omega |
      LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n ω) (t : Real) = n
      ∧ ∑ i ∈ Finset.range n, Y i ω = x - b * (t : Real)} ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hx
    rw [hdecomp]
    have hsum : ∑' n : ℕ, μ {ω : Omega |
        LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n ω) (t : Real) = n
        ∧ ∑ i ∈ Finset.range n, Y i ω = x - b * (t : Real)} = 0 := by
      simp only [hcon, tsum_zero]
    exact le_antisymm ((measure_iUnion_le _).trans hsum.le) zero_le
  obtain ⟨l, hl, hlsum⟩ := sum_atom_aux μ τ Y r ν' hd n (x - b * (t : Real)) (by
    intro h0
    exact hnE (measure_mono_null (fun ω hω => hω.2) h0))
  refine ⟨l, hl, ?_⟩
  rw [← hlsum]; ring
