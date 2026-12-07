-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.prm_atom_enumeration
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T13:51:31.028521+00:00
-- url     : https://prove2.me/submissions/40de75c3-7b30-4f36-9aae-6bcd27ecd5ee

import Definitions.hex_02.hex_9b.Def_Kyprianou_Ch10_LevyStochCalc_Poisson_Atomic_KLS
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Mathlib
import Theorems.hex_db.hex_4a.Thm_Kyprianou_Ch02_integerValuedFiniteDiracV1
import Theorems.hex_c9.hex_99.Thm_LevyStochCalc_Poisson_ae_isIntegerValued_restrict_kls

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

/-- The count-to-natural map `x ↦ ⌊x.toReal⌋₊` is measurable.
NOTE: there is NO `ENNReal.toNat` in Mathlib v4.33.1 — the name does not exist, so the
count is taken with `Nat.floor ∘ ENNReal.toReal` instead. -/
theorem measurable_natFloor_toReal :
    Measurable (fun x : ℝ≥0∞ => ⌊ENNReal.toReal x⌋₊) :=
  Nat.measurable_floor.comp ENNReal.measurable_toReal

/-- A finite sum of Dirac masses evaluated on a measurable set: only the atoms in the
set contribute, with their coefficients. Proved by Finset induction. -/
theorem dirac_sum_apply {s : Finset (ℝ × ℝ)} {c : ℝ × ℝ → ℝ≥0∞} {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    (∑ a ∈ s, c a • Measure.dirac a) A = ∑ a ∈ s.filter (· ∈ A), c a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hmem : a ∈ A
    · rw [Finset.filter_insert, if_pos hmem, Finset.sum_insert]
      · rw [Measure.add_apply, ih]
        have h1 : (c a • Measure.dirac a) A = c a := by
          rw [Measure.smul_apply, Measure.dirac_apply' a hA, Set.indicator_of_mem hmem]
          simp
        rw [h1]
      · intro h
        exact ha (Finset.mem_filter.mp h).1
    · rw [Finset.filter_insert, if_neg hmem, Measure.add_apply, ih]
      have h1 : (c a • Measure.dirac a) A = 0 := by
        rw [Measure.smul_apply, Measure.dirac_apply' a hA, Set.indicator_of_notMem hmem]
        simp
      rw [h1, zero_add]

/-- A constant Dirac sum: `card` copies of one Dirac mass. Proved by Finset induction
(used where `Finset.sum_const` would leave a `ℕ`-scalar that has no `ℝ≥0∞`-scalar
lemma in this Mathlib version). -/
theorem dirac_const_sum (s : Finset ℕ) (a : ℝ × ℝ) :
    (∑ _n ∈ s, Measure.dirac a) = (s.card : ℝ≥0∞) • Measure.dirac a := by
  induction s using Finset.induction with
  | empty => simp
  | insert n s hn ih =>
    rw [Finset.sum_insert hn, ih, Finset.card_insert_of_notMem hn]
    rw [show ((s.card + 1 : ℕ) : ℝ≥0∞) = (s.card : ℝ≥0∞) + 1 by push_cast; ring]
    rw [add_smul, one_smul]
    exact add_comm _ _

/-- The threshold count: mass of `N.N ω` in the part of piece `k` whose `e`-key is `< q`. -/
noncomputable def keyCount
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (e : ℝ × ℝ ≃ᵐ ℝ≥0) (k : ℕ) (q : ℚ≥0) (ω : Ω₀) : ℝ≥0∞ :=
  N.N ω ((e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
    ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)

/-- The rational-sInf selector: the `n`-th key of piece `k` at `ω`, as the `sInf` of
the rational thresholds whose count exceeds `n`. Every subset of `ℝ≥0` is bounded
below by `0`, so `sInf` is well-behaved here (unlike the `ℝ`-valued version). -/
noncomputable def keySel
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (e : ℝ × ℝ ≃ᵐ ℝ≥0) (k : ℕ) (n : ℕ) (ω : Ω₀) : ℝ≥0 :=
  sInf {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧ (n : ℝ≥0∞) < keyCount N e k q ω}

/-- The piece count as a natural. -/
noncomputable def keyCountNat
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (k : ℕ) (ω : Ω₀) : ℕ :=
  ⌊ENNReal.toReal (N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))⌋₊

/-- The `n`-th atom of piece `k` at `ω`: the `e`-preimage of the selector value,
junk `(0, 0)` when `n` is out of range. -/
noncomputable def atomCoord
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (e : ℝ × ℝ ≃ᵐ ℝ≥0) (k : ℕ) (n : ℕ) (ω : Ω₀) : ℝ × ℝ :=
  if n < keyCountNat N k ω then e.symm (keySel N e k n ω) else (0, 0)

theorem _root_.solution
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∃ K : ℕ → Ω₀ → ℕ, ∃ X : ℕ → ℕ → Ω₀ → ℝ × ℝ,
      (∀ k, Measurable (K k)) ∧
      (∀ k n, Measurable (X k n)) ∧
      (∀ k, ∀ᵐ ω ∂P, (K k ω : ℝ≥0∞) =
        N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) ∧
      (∀ k, ∀ᵐ ω ∂P, (N.N ω).restrict (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
        = ∑ n ∈ Finset.range (K k ω), Measure.dirac (X k n ω)) := by
  -- The Borel isomorphism onto `ℝ≥0` keys (Borel Isomorphism Theorem).
  have hnc1 : ¬ Countable (ℝ × ℝ) := by
    have h : Uncountable (ℝ × ℝ) :=
      (show Function.Injective (fun t : ℝ => (t, (0 : ℝ))) from
        fun a b h => congrArg Prod.fst h).uncountable
    exact h.not_countable
  have hnc2 : ¬ Countable ℝ≥0 := by
    have h : Uncountable ℝ≥0 :=
      (show Function.Injective (fun t : ℝ => (⟨Real.exp t, (Real.exp_pos t).le⟩ : ℝ≥0)) from
        fun a b h => Real.exp_injective (congrArg Subtype.val h)).uncountable
    exact h.not_countable
  set e : ℝ × ℝ ≃ᵐ ℝ≥0 :=
    PolishSpace.measurableEquivOfNotCountable hnc1 hnc2 with he_def
  -- Finite reference intensity of every piece (H1′ pattern).
  have hfin : ∀ k, LevyStochCalc.Poisson.referenceIntensity ν
      (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) ≠ ⊤ := by
    intro k
    have hle : LevyStochCalc.Poisson.referenceIntensity ν
        (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
        ≤ ((volume : Measure ℝ).prod ν)
          (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) := by
      show ((volume.restrict (Set.Ici (0 : ℝ))).prod ν)
          (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
        ≤ ((volume : Measure ℝ).prod ν)
          (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
      gcongr
      · exact MeasureTheory.Measure.restrict_le_self
    exact ne_top_of_le_ne_top
      (ProbabilityTheory.measure_prmPiece_lt_top (m := (volume : Measure ℝ).prod ν)).ne hle
  -- The threshold counts are measurable in `ω`.
  have hCmeas : ∀ k q, Measurable (keyCount N e k q) := by
    intro k q
    show Measurable (fun ω =>
      N.N ω ((e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
        ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))
    exact N.measurable_eval
      ((e.measurable measurableSet_Iio).inter
        (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν)))
  -- The selector is measurable in `ω`: the preimage of `Iio t` is a countable
  -- union/intersection of threshold-count level sets.
  have hpre : ∀ k n t, MeasurableSet ((keySel N e k n) ⁻¹' Set.Iio t) := by
    intro k n t
    have hset : (keySel N e k n) ⁻¹' Set.Iio t
        = (⋃ q ∈ {q : ℚ≥0 | (q : ℝ≥0) < t}, {ω | (n : ℝ≥0∞) < keyCount N e k q ω})
          ∪ ((⋂ q : ℚ≥0, {ω | ¬ (n : ℝ≥0∞) < keyCount N e k q ω}) ∩
            {ω | (0 : ℝ≥0) < t}) := by
      ext ω
      show sInf {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
          (n : ℝ≥0∞) < keyCount N e k q ω} < t ↔ _
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_setOf_eq, exists_prop]
      constructor
      · intro hu
        by_cases hne : ({x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
            (n : ℝ≥0∞) < keyCount N e k q ω}).Nonempty
        · left
          obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hne hu
          obtain ⟨q, rfl, hq⟩ := hx
          exact ⟨q, hxt, hq⟩
        · right
          rw [Set.not_nonempty_iff_eq_empty.mp hne, NNReal.sInf_empty] at hu
          refine ⟨?_, hu⟩
          intro q hq
          exact hne ⟨(q : ℝ≥0), q, rfl, hq⟩
      · rintro (⟨q, hq1, hq2⟩ | ⟨hall, h0t⟩)
        · exact lt_of_le_of_lt
            (csInf_le (OrderBot.bddBelow _) ⟨q, rfl, hq2⟩) hq1
        · have hS' : {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
              (n : ℝ≥0∞) < keyCount N e k q ω} = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro x hx
            obtain ⟨q, rfl, hq⟩ := hx
            exact hall q hq
          rw [hS', NNReal.sInf_empty]
          exact h0t
    rw [hset]
    apply MeasurableSet.union
    · apply MeasurableSet.biUnion (Set.countable_univ.mono (Set.subset_univ _))
      intro q _
      exact (hCmeas k q) measurableSet_Ioi
    · apply MeasurableSet.inter
      · apply MeasurableSet.iInter
        intro q
        exact ((hCmeas k q) measurableSet_Ioi).compl
      · by_cases ht : (0 : ℝ≥0) < t
        · have hU : {ω : Ω₀ | (0 : ℝ≥0) < t} = Set.univ := by simp [ht]
          rw [hU]
          exact MeasurableSet.univ
        · have hE : {ω : Ω₀ | (0 : ℝ≥0) < t} = ∅ := by simp [ht]
          rw [hE]
          exact MeasurableSet.empty
  have hu_meas : ∀ k n, Measurable (keySel N e k n) := by
    intro k n
    apply measurable_of_Iio
    intro t
    exact hpre k n t
  -- The piece counts are measurable in `ω`.
  have hKmeas : ∀ k, Measurable (keyCountNat N k) := by
    intro k
    show Measurable (fun ω =>
      ⌊ENNReal.toReal
        (N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))⌋₊)
    exact measurable_natFloor_toReal.comp
      (N.measurable_eval
        (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν)))
  refine ⟨keyCountNat N, atomCoord N e, ?_, ?_, ?_, ?_⟩
  · exact hKmeas
  · intro k n
    show Measurable (fun ω =>
      if n < keyCountNat N k ω then e.symm (keySel N e k n ω) else (0, 0))
    apply Measurable.ite
    · exact (hKmeas k) measurableSet_Ioi
    · exact e.symm.measurable.comp (hu_meas k n)
    · exact measurable_const
  · -- Conjunct 3: the count identity (H1′ argument).
    intro k
    filter_upwards [N.integer_valued
      (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν)) (hfin k)]
      with ω hω
    obtain ⟨n, hn⟩ := hω
    show (⌊ENNReal.toReal
      (N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))⌋₊ : ℝ≥0∞) = _
    rw [hn]
    simp
  · -- Conjunct 4: the Dirac-sum identity (fiber route).
    intro k
    filter_upwards [LevyStochCalc.Poisson.ae_isIntegerValued_restrict_kls N
      (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν)) (hfin k)]
      with ω hInt
    set μr := (N.N ω).restrict
      (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) with hμr_def
    have hInt' : LevyStochCalc.Probability.IsIntegerValued μr := hInt
    obtain ⟨nT, hnT⟩ := hInt' Set.univ MeasurableSet.univ
    have htot : (N.N ω) (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
        = (nT : ℝ≥0∞) := by
      have h := hnT
      rw [hμr_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
      exact h
    have hKeq : keyCountNat N k ω = nT := by
      show ⌊ENNReal.toReal
        (N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))⌋₊ = nT
      rw [htot, ENNReal.toReal_natCast, Nat.floor_natCast]
    obtain ⟨s, hs⟩ := Kyprianou.Ch02.integerValuedFiniteDiracV1 μr hInt'
    set c : ℝ × ℝ → ℕ := fun a => ⌊ENNReal.toReal (μr {a})⌋₊ with hc_def
    have hc : ∀ a : ℝ × ℝ, μr {a} = (c a : ℝ≥0∞) := by
      intro a
      obtain ⟨n, hn⟩ := hInt' {a} (measurableSet_singleton a)
      have hca : c a = n := by
        show ⌊ENNReal.toReal (μr {a})⌋₊ = n
        rw [hn, ENNReal.toReal_natCast, Nat.floor_natCast]
      rw [hn, hca]
    set s' := s.filter (fun a => 0 < c a) with hs'_def
    -- Atoms with positive mass lie in the piece.
    have hmem : ∀ a : ℝ × ℝ, μr {a} ≠ 0 →
        a ∈ ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k := by
      intro a hca
      by_contra hna
      apply hca
      have hempty : ({a} : Set (ℝ × ℝ)) ∩
          ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        rw [Set.mem_singleton_iff] at hx1
        exact hna (hx1 ▸ hx2)
      rw [hμr_def, Measure.restrict_apply (measurableSet_singleton a), hempty, measure_empty]
    have hmem' : ∀ a ∈ s', a ∈ ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k := by
      intro a ha
      apply hmem
      rw [hc a]
      have hpos : 0 < c a := (Finset.mem_filter.mp ha).2
      exact_mod_cast hpos.ne'
    -- Total mass as a sum of multiplicities.
    have hsumNat : nT = ∑ a ∈ s', c a := by
      have hsum : (nT : ℝ≥0∞) = ∑ a ∈ s, μr {a} := by
        have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ) hs
        rw [hnT] at h
        rw [h, dirac_sum_apply MeasurableSet.univ]
        simp
      have h1 : (∑ a ∈ s', (c a : ℝ≥0∞)) = ∑ a ∈ s, (c a : ℝ≥0∞) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h0 : 0 < c a
        · rw [if_pos h0]
        · rw [if_neg h0]
          have hca : c a = 0 := Nat.eq_zero_of_not_pos h0
          rw [hca]
          simp
      have h2 : (nT : ℝ≥0∞) = (∑ a ∈ s', (c a : ℝ≥0∞)) := by
        calc (nT : ℝ≥0∞) = ∑ a ∈ s, μr {a} := hsum
          _ = ∑ a ∈ s, (c a : ℝ≥0∞) :=
            Finset.sum_congr rfl (fun a _ => hc a)
          _ = ∑ a ∈ s', (c a : ℝ≥0∞) := h1.symm
      have h3 : ((∑ a ∈ s', c a : ℕ) : ℝ≥0∞) = ∑ a ∈ s', (c a : ℝ≥0∞) := by
        push_cast
        rfl
      rw [← h3] at h2
      exact_mod_cast h2
    -- (Q) the threshold count.
    have hQ : ∀ q : ℚ≥0, keyCount N e k q ω =
        ∑ a ∈ s'.filter (fun a => e a < (q : ℝ≥0)), (c a : ℝ≥0∞) := by
      intro q
      show (N.N ω) ((e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
          ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) = _
      have hAmeas : MeasurableSet ((e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
          ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) :=
        (e.measurable measurableSet_Iio).inter
          (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν))
      have hCeq : (N.N ω) ((e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
            ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
          = μr ((e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
            ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) := by
        rw [hμr_def, Measure.restrict_apply hAmeas, Set.inter_assoc, Set.inter_self]
      rw [hCeq, hs, dirac_sum_apply hAmeas]
      have hsumQ : ∑ a ∈ s.filter (· ∈ (e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
            ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k), μr {a}
          = ∑ a ∈ s'.filter (fun a => e a < (q : ℝ≥0)), (c a : ℝ≥0∞) := by
        have hsub : s'.filter (fun a => e a < (q : ℝ≥0)) ⊆
            s.filter (· ∈ (e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
              ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) := by
          intro a ha
          rw [Finset.mem_filter] at ha ⊢
          obtain ⟨ha', hlt⟩ := ha
          obtain ⟨has, hpos⟩ := Finset.mem_filter.mp ha'
          exact ⟨has, hlt, hmem' a ha'⟩
        have hstep1 : ∑ a ∈ s.filter (· ∈ (e ⁻¹' Set.Iio (q : ℝ≥0)) ∩
              ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k), μr {a}
            = ∑ a ∈ s'.filter (fun a => e a < (q : ℝ≥0)), μr {a} := by
          apply Eq.symm
          apply Finset.sum_subset hsub
          intro a ha ha'
          have hca : c a = 0 := by
            by_contra h0
            apply ha'
            rw [Finset.mem_filter]
            obtain ⟨has, hA⟩ := Finset.mem_filter.mp ha
            exact ⟨Finset.mem_filter.mpr ⟨has, Nat.pos_of_ne_zero h0⟩, hA.1⟩
          rw [hc a, hca]
          simp
        rw [hstep1]
        exact Finset.sum_congr rfl (fun a _ => hc a)
      convert hsumQ using 2
      -- The only remaining mismatch is the `DecidablePred` instance of the membership
      -- filter (`dirac_sum_apply` inferred it one way, the proof another);
      -- `filter_congr_decidable` is designed exactly for this.
      rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable]
    -- The selector set is nonempty below the total.
    have hsne : s'.Nonempty → ∀ n : ℕ, n < nT →
        ({x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
          (n : ℝ≥0∞) < keyCount N e k q ω}).Nonempty := by
      intro hs' n hn
      -- a rational above the maximal key
      set kmax := (s'.image e).max' (hs'.image e) with hkmax_def
      obtain ⟨a_max, ha_max, he_max⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (s'.image e) (hs'.image e))
      set Q' : ℚ≥0 := ((⌈(kmax : ℝ)⌉₊ + 1 : ℕ) : ℚ≥0) with hQ'_def
      have hkmax_lt : kmax < (Q' : ℝ≥0) := by
        have h1 : (kmax : ℝ) ≤ ⌈(kmax : ℝ)⌉₊ := Nat.le_ceil _
        have h2 : (⌈(kmax : ℝ)⌉₊ : ℝ) < ⌈(kmax : ℝ)⌉₊ + 1 := by
          exact_mod_cast Nat.lt_succ_self _
        have h3 : ((Q' : ℚ≥0) : ℝ) = (⌈(kmax : ℝ)⌉₊ + 1 : ℝ) := by
          simp [hQ'_def]
        have h4 : (kmax : ℝ) < ((Q' : ℚ≥0) : ℝ) := by
          rw [h3]
          exact lt_of_le_of_lt h1 h2
        exact_mod_cast h4
      have hCtop : keyCount N e k Q' ω = (nT : ℝ≥0∞) := by
        rw [hQ]
        have hfil : s'.filter (fun a => e a < (Q' : ℝ≥0)) = s' := by
          apply Finset.filter_true_of_mem
          intro a ha
          have hle : e a ≤ kmax :=
            Finset.le_max' (s'.image e) (e a) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
          exact lt_of_le_of_lt hle hkmax_lt
        rw [hfil, ← Nat.cast_sum, ← hsumNat]
      refine ⟨(Q' : ℝ≥0), Q', rfl, ?_⟩
      rw [hCtop]
      exact_mod_cast hn
    -- The selector equals the sInf of its threshold set (by definition).
    -- Rank functions on the support.
    set below : ℝ × ℝ → ℕ := fun a => ∑ b ∈ s'.filter (fun b => e b < e a), c b with hbelow_def
    set upto : ℝ × ℝ → ℕ := fun a => below a + c a with hupto_def
    have hupto_le : ∀ a ∈ s', upto a = ∑ b ∈ s'.filter (fun b => e b ≤ e a), c b := by
      intro a ha
      have hsplit : s'.filter (fun b => e b ≤ e a)
          = s'.filter (fun b => e b < e a) ∪ {a} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro ⟨hb, hle⟩
          rcases lt_or_eq_of_le hle with h | h
          · exact Or.inl ⟨hb, h⟩
          · exact Or.inr (e.toEquiv.injective h)
        · rintro (⟨hb, h⟩ | rfl)
          · exact ⟨hb, le_of_lt h⟩
          · exact ⟨ha, le_rfl⟩
      show below a + c a = _
      rw [hsplit, Finset.sum_union]
      · simp [Finset.sum_singleton, hbelow_def]
      · rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_filter]
        rintro ⟨-, hlt⟩
        exact lt_irrefl _ hlt
    have hupto_le_nT : ∀ a ∈ s', upto a ≤ nT := by
      intro a ha
      rw [hupto_le a ha, hsumNat]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro b _ _
        exact Nat.zero_le _
    have hs'ne : ∀ n : ℕ, n < nT → s'.Nonempty := by
      intro n hn
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsumNat
      omega
    -- (C) the threshold count jumps exactly at the atom's key.
    have hCiff : ∀ n : ℕ, ∀ a ∈ s', below a ≤ n → n < upto a → ∀ q : ℚ≥0,
        ((n : ℝ≥0∞) < keyCount N e k q ω) ↔ (e a < (q : ℝ≥0)) := by
      intro n a ha h1 h2 q
      rw [hQ q]
      constructor
      · intro h
        have h' : n < ∑ b ∈ s'.filter (fun b => e b < (q : ℝ≥0)), c b := by
          exact_mod_cast h
        by_contra hle
        push_neg at hle
        have hsub : s'.filter (fun b => e b < (q : ℝ≥0))
            ⊆ s'.filter (fun b => e b < e a) := by
          intro b hb
          rw [Finset.mem_filter] at hb ⊢
          exact ⟨hb.1, lt_of_lt_of_le hb.2 hle⟩
        have hle2 : ∑ b ∈ s'.filter (fun b => e b < (q : ℝ≥0)), c b ≤ below a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => Nat.zero_le (c b))
        exact absurd (le_trans hle2 h1) (not_le_of_gt h')
      · intro hq
        have hunion : s'.filter (fun b => e b < e a) ∪ {a}
            ⊆ s'.filter (fun b => e b < (q : ℝ≥0)) := by
          intro b hb
          rw [Finset.mem_union, Finset.mem_singleton] at hb
          rw [Finset.mem_filter]
          rcases hb with hb | rfl
          · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
            exact ⟨hb1, lt_trans hb2 hq⟩
          · exact ⟨ha, hq⟩
        have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hunion
          (fun b _ _ => Nat.zero_le (c b))
        have hsum_union : ∑ b ∈ s'.filter (fun b => e b < e a) ∪ {a}, c b
            = below a + c a := by
          rw [Finset.sum_union]
          · simp [Finset.sum_singleton, hbelow_def]
          · rw [Finset.disjoint_singleton_right]
            simp only [Finset.mem_filter]
            rintro ⟨-, hlt⟩
            exact lt_irrefl _ hlt
        have hle3 : below a + c a ≤ ∑ b ∈ s'.filter (fun b => e b < (q : ℝ≥0)), c b := by
          rw [← hsum_union]
          exact hle2
        exact_mod_cast lt_of_lt_of_le h2 hle3
    -- (P1-forward) the selector lands on the atom's key inside its multiplicity interval.
    have hFwd : ∀ n : ℕ, n < nT → ∀ a ∈ s', below a ≤ n → n < upto a →
        keySel N e k n ω = e a := by
      intro n hn a ha h1 h2
      show sInf {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
          (n : ℝ≥0∞) < keyCount N e k q ω} = e a
      apply le_antisymm
      · by_contra hlt
        push_neg at hlt
        have hltR : (e a : ℝ) < ((sInf {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
            (n : ℝ≥0∞) < keyCount N e k q ω} : ℝ≥0) : ℝ) := by exact_mod_cast hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hltR
        have hq0 : (0 : ℚ) ≤ q := by
          have h0 : (0 : ℝ) ≤ (q : ℝ) :=
            le_trans (NNReal.coe_nonneg _) (le_of_lt hq1)
          exact_mod_cast h0
        set Q : ℚ≥0 := ⟨q, hq0⟩ with hQ_def
        have hQeq : (((Q : ℚ≥0) : ℝ≥0) : ℝ) = (q : ℝ) := rfl
        have hCQ : (n : ℝ≥0∞) < keyCount N e k Q ω :=
          (hCiff n a ha h1 h2 Q).mpr (by
            have hlt' : (e a : ℝ) < (((Q : ℚ≥0) : ℝ≥0) : ℝ) := by
              rw [hQeq]
              exact hq1
            exact_mod_cast hlt')
        have hle : sInf {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
            (n : ℝ≥0∞) < keyCount N e k q ω} ≤ (Q : ℝ≥0) :=
          csInf_le (OrderBot.bddBelow _) ⟨Q, rfl, hCQ⟩
        have hltQ : (Q : ℝ≥0) < sInf {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
            (n : ℝ≥0∞) < keyCount N e k q ω} := by
          have hlt' : (((Q : ℚ≥0) : ℝ≥0) : ℝ) <
              ((sInf {x : ℝ≥0 | ∃ q : ℚ≥0, (q : ℝ≥0) = x ∧
                (n : ℝ≥0∞) < keyCount N e k q ω} : ℝ≥0) : ℝ) := by
            rw [hQeq]
            exact hq2
          exact_mod_cast hlt'
        exact absurd (lt_of_le_of_lt hle hltQ) (lt_irrefl _)
      · apply le_csInf
        · exact hsne (hs'ne n hn) n hn
        · intro x hx
          obtain ⟨q, rfl, hq⟩ := hx
          exact le_of_lt ((hCiff n a ha h1 h2 q).mp hq)
    -- Interval existence: the multiplicity intervals partition `[0, nT)`.
    have hex : ∀ n : ℕ, n < nT → ∃ a ∈ s', below a ≤ n ∧ n < upto a := by
      intro n hn
      have hs'ne' := hs'ne n hn
      set T := s'.filter (fun a => n < upto a) with hT_def
      have hTne : T.Nonempty := by
        obtain ⟨a_max, ha_max, he_max⟩ :=
          Finset.mem_image.mp (Finset.max'_mem (s'.image e) (hs'ne'.image e))
        have hup : upto a_max = nT := by
          have hfil : s'.filter (fun b => e b ≤ e a_max) = s' := by
            apply Finset.filter_true_of_mem
            intro b hb
            rw [he_max]
            exact Finset.le_max' (s'.image e) (e b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
          rw [hupto_le a_max ha_max, hfil, hsumNat]
        refine ⟨a_max, ?_⟩
        rw [hT_def]
        exact Finset.mem_filter.mpr ⟨ha_max, by rw [hup]; exact hn⟩
      obtain ⟨a₀, ha₀, he₀⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (T.image e) (hTne.image e))
      have ha₀T : a₀ ∈ s' ∧ n < upto a₀ := Finset.mem_filter.mp ha₀
      refine ⟨a₀, ha₀T.1, ?_, ha₀T.2⟩
      by_contra hlt
      push_neg at hlt
      have hbelow_ne : (s'.filter (fun b => e b < e a₀)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : below a₀ = 0 := by
          have h0' : (∑ b ∈ s'.filter (fun b => e b < e a₀), c b) = 0 := by
            rw [hempty, Finset.sum_empty]
          exact h0'
        omega
      obtain ⟨b₀, hb₀, he_b₀⟩ := Finset.mem_image.mp
        (Finset.max'_mem ((s'.filter (fun b => e b < e a₀)).image e) (hbelow_ne.image e))
      obtain ⟨hb₀s, hb₀lt⟩ := Finset.mem_filter.mp hb₀
      have hup_b₀ : upto b₀ = below a₀ := by
        rw [hupto_le b₀ hb₀s]
        have hfil : s'.filter (fun b => e b ≤ e b₀)
            = s'.filter (fun b => e b < e a₀) := by
          ext b
          simp only [Finset.mem_filter]
          constructor
          · intro ⟨hb, hle⟩
            exact ⟨hb, lt_of_le_of_lt hle hb₀lt⟩
          · intro ⟨hb, hlt2⟩
            refine ⟨hb, ?_⟩
            have hle : e b ≤ ((s'.filter (fun b => e b < e a₀)).image e).max'
                (hbelow_ne.image e) :=
              Finset.le_max' ((s'.filter (fun b => e b < e a₀)).image e) (e b)
                (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hlt2⟩, rfl⟩)
            rw [← he_b₀] at hle
            exact hle
        rw [hfil]
      have hb₀T : b₀ ∈ T := by
        rw [hT_def]
        exact Finset.mem_filter.mpr ⟨hb₀s, by rw [hup_b₀]; exact hlt⟩
      have hmem_img : e b₀ ∈ T.image e := Finset.mem_image.mpr ⟨b₀, hb₀T, rfl⟩
      have hle_min : (T.image e).min' (hTne.image e) ≤ e b₀ :=
        Finset.min'_le (T.image e) (e b₀) hmem_img
      rw [← he₀] at hle_min
      exact absurd hle_min (not_le_of_gt hb₀lt)
    -- (P1) the selector value determines the atom.
    have hP1 : ∀ n : ℕ, n < nT → ∀ a ∈ s', (keySel N e k n ω = e a) ↔
        (below a ≤ n ∧ n < upto a) := by
      intro n hn a ha
      constructor
      · intro hsel
        obtain ⟨b, hb, hbb⟩ := hex n hn
        have h2 : keySel N e k n ω = e b := hFwd n hn b hb hbb.1 hbb.2
        have hba : b = a := e.toEquiv.injective (by rw [h2] at hsel; exact hsel)
        subst hba
        exact hbb
      · intro ⟨h1, h2⟩
        exact hFwd n hn a ha h1 h2
    -- The fiber over an atom is its multiplicity interval.
    have hfib : ∀ a ∈ s', (Finset.range nT).filter (fun n => atomCoord N e k n ω = a)
        = Finset.Ico (below a) (upto a) := by
      intro a ha
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · intro ⟨hnT', hX⟩
        have hsel : keySel N e k n ω = e a := by
          have hlt : n < keyCountNat N k ω := by rw [hKeq]; exact hnT'
          unfold atomCoord at hX
          rw [if_pos hlt] at hX
          rw [← hX]
          exact (e.toEquiv.apply_symm_apply _).symm
        exact (hP1 n hnT' a ha).mp hsel
      · intro ⟨h1, h2⟩
        have hnT' : n < nT := lt_of_lt_of_le h2 (hupto_le_nT a ha)
        refine ⟨hnT', ?_⟩
        unfold atomCoord
        rw [if_pos (by rw [hKeq]; exact hnT')]
        rw [(hP1 n hnT' a ha).mpr ⟨h1, h2⟩]
        exact e.toEquiv.symm_apply_apply a
    -- Assembly: the Dirac sum over the range equals the atom sum.
    have hz : (∑ a ∈ s, μr {a} • Measure.dirac a)
        = ∑ a ∈ s', μr {a} • Measure.dirac a := by
      exact (Finset.sum_subset (Finset.filter_subset _ _)
        (fun a ha ha' => by
          have hca : c a = 0 := by
            by_contra h0
            exact ha' (Finset.mem_filter.mpr ⟨ha, Nat.pos_of_ne_zero h0⟩)
          rw [hc a, hca]
          simp)).symm
    have hmaps : ∀ n ∈ Finset.range nT, atomCoord N e k n ω ∈ s' := by
      intro n hn
      rw [Finset.mem_range] at hn
      obtain ⟨a, ha, hbb⟩ := hex n hn
      have hX : atomCoord N e k n ω = a := by
        unfold atomCoord
        rw [if_pos (by rw [hKeq]; exact hn)]
        rw [(hP1 n hn a ha).mpr hbb]
        exact e.toEquiv.symm_apply_apply a
      rw [hX]
      exact ha
    have hfibsum : ∀ a ∈ s', ∑ n ∈ (Finset.range nT).filter
          (fun n => atomCoord N e k n ω = a), Measure.dirac (atomCoord N e k n ω)
        = (c a : ℝ≥0∞) • Measure.dirac a := by
      intro a ha
      have hterms : ∀ n ∈ (Finset.range nT).filter (fun n => atomCoord N e k n ω = a),
          Measure.dirac (atomCoord N e k n ω) = Measure.dirac a := by
        intro n hn
        rw [(Finset.mem_filter.mp hn).2]
      rw [Finset.sum_congr rfl hterms, hfib a ha, dirac_const_sum]
      have hcard : (Finset.Ico (below a) (upto a)).card = c a := by
        rw [Nat.card_Ico]
        show (below a + c a) - below a = c a
        omega
      rw [hcard]
    calc μr = ∑ a ∈ s', μr {a} • Measure.dirac a := by rw [← hz]; exact hs
      _ = ∑ a ∈ s', (c a : ℝ≥0∞) • Measure.dirac a :=
        Finset.sum_congr rfl (fun a _ => by rw [hc a])
      _ = ∑ a ∈ s', ∑ n ∈ (Finset.range nT).filter (fun n => atomCoord N e k n ω = a),
            Measure.dirac (atomCoord N e k n ω) :=
        Finset.sum_congr rfl (fun a ha => (hfibsum a ha).symm)
      _ = ∑ n ∈ Finset.range nT, Measure.dirac (atomCoord N e k n ω) :=
        Finset.sum_fiberwise_of_maps_to hmaps
          (fun n => Measure.dirac (atomCoord N e k n ω))
      _ = ∑ n ∈ Finset.range (keyCountNat N k ω), Measure.dirac (atomCoord N e k n ω) := by
        rw [hKeq]

end Levy
end Ch10
end Kyprianou
