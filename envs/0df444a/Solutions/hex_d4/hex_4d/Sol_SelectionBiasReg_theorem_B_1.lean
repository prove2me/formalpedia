-- Prove2me | solution 1 for SelectionBiasReg.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:44:55.92801+00:00
-- url     : https://prove2.me/submissions/8d5cf431-94d8-4778-83a2-7ddcf931be33

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_06.hex_51.Def_SelectionBiasReg_Estimation
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace L41

variable {X : Type*} [MeasurableSpace X]

lemma measurable_some' : Measurable (some : ℝ → Option ℝ) := fun _ h => h

lemma measurable_getD : Measurable (fun o : Option ℝ => o.getD 0) := fun _ hB => hB

lemma measurableSet_ne_none : MeasurableSet {o : Option ℝ | o ≠ none} := by
  show MeasurableSet (some ⁻¹' {o : Option ℝ | o ≠ none})
  convert MeasurableSet.univ (α := ℝ)
  ext y; simp

lemma measurableSet_N : MeasurableSet {z : X × Option ℝ | z.2 ≠ none} :=
  measurable_snd measurableSet_ne_none

lemma measurable_G : Measurable (fun z : X × Option ℝ => (z.1, z.2.getD 0)) :=
  measurable_fst.prodMk (measurable_getD.comp measurable_snd)

lemma measurable_reveal {f : X → ℝ} {s : X → ℝ → ℝ} (hf : Measurable f)
    (hs : Measurable (Function.uncurry s)) : Measurable (reveal f s) := by
  unfold reveal
  refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
  have hY : Measurable (fun p : (X × ℝ) × ℝ => f p.1.1 + p.1.2) :=
    (hf.comp (measurable_fst.comp measurable_fst)).add (measurable_snd.comp measurable_fst)
  have hS : Measurable (fun p : (X × ℝ) × ℝ => s p.1.1 (f p.1.1 + p.1.2)) :=
    hs.comp ((measurable_fst.comp measurable_fst).prodMk hY)
  exact Measurable.ite (measurableSet_le measurable_snd hS) (measurable_some'.comp hY)
    measurable_const

/-- The observed (uncensored) part of a law on `X × (ℝ ∪ {∅})`, as a measure on `X × ℝ`. -/
noncomputable def obsPart (ρ : Measure (X × Option ℝ)) : Measure (X × ℝ) :=
  (ρ.restrict {z | z.2 ≠ none}).map (fun z => (z.1, z.2.getD 0))

lemma obsPart_apply (ρ : Measure (X × Option ℝ)) {E : Set (X × ℝ)} (hE : MeasurableSet E) :
    obsPart ρ E = ρ ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩
      {z | z.2 ≠ none}) := by
  rw [obsPart, Measure.map_apply measurable_G hE, Measure.restrict_apply (measurable_G hE)]

/-- A finite measure on `X × (ℝ ∪ {∅})` is determined by its `X`-marginal and its observed part. -/
lemma measure_formula (ρ : Measure (X × Option ℝ)) [IsFiniteMeasure ρ]
    {C : Set (X × Option ℝ)} (hC : MeasurableSet C) :
    ρ C = obsPart ρ ((fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C) +
      ((ρ.map Prod.fst) ((fun x : X => (x, (none : Option ℝ))) ⁻¹' C) -
        obsPart ρ (((fun x : X => (x, (none : Option ℝ))) ⁻¹' C) ×ˢ Set.univ)) := by
  have hm1 : Measurable (fun p : X × ℝ => (p.1, some p.2)) :=
    measurable_fst.prodMk (measurable_some'.comp measurable_snd)
  have hm2 : Measurable (fun x : X => (x, (none : Option ℝ))) :=
    measurable_id.prodMk measurable_const
  set E := (fun p : X × ℝ => (p.1, some p.2)) ⁻¹' C with hEdef
  set A := (fun x : X => (x, (none : Option ℝ))) ⁻¹' C with hAdef
  have hE : MeasurableSet E := hm1 hC
  have hA : MeasurableSet A := hm2 hC
  set N := {z : X × Option ℝ | z.2 ≠ none}
  rw [obsPart_apply _ hE, obsPart_apply _ (hA.prod MeasurableSet.univ),
    Measure.map_apply measurable_fst hA]
  have h1 : C ∩ N = (fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩ N := by
    ext ⟨x, o⟩
    cases o with
    | none => simp [N]
    | some y => simp [N, E]
  have h2 : C \ N = Prod.fst ⁻¹' A \
      ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' (A ×ˢ Set.univ) ∩ N) := by
    ext ⟨x, o⟩
    cases o with
    | none => simp [N, A]
    | some y => simp [N]
  have h3 : (fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' (A ×ˢ Set.univ) ∩ N ⊆
      Prod.fst ⁻¹' A := by
    intro z hz; exact hz.1.1
  rw [← measure_inter_add_sdiff C measurableSet_N, h1, h2,
    measure_sdiff h3 ((measurable_G (hA.prod MeasurableSet.univ)).inter measurableSet_N).nullMeasurableSet
      (measure_ne_top _ _)]

lemma measure_ext_of (ρ₁ ρ₂ : Measure (X × Option ℝ)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h1 : ρ₁.map Prod.fst = ρ₂.map Prod.fst) (h2 : obsPart ρ₁ = obsPart ρ₂) : ρ₁ = ρ₂ := by
  ext C hC
  rw [measure_formula ρ₁ hC, measure_formula ρ₂ hC, h1, h2]

lemma noiseLaw_univ {q : ℝ → ℝ} (hq : IsProbDensity q) : noiseLaw q Set.univ = 1 := by
  rw [noiseLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hq.2.2]

lemma unifLaw_univ : unifLaw Set.univ = 1 := by
  simp [unifLaw]

lemma unifLaw_Iic {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unifLaw (Set.Iic t) = ENNReal.ofReal t := by
  rw [unifLaw, Measure.restrict_apply measurableSet_Iic]
  apply le_antisymm
  · calc volume (Set.Iic t ∩ Set.Ioo 0 1) ≤ volume (Set.Icc 0 t) := by
          apply measure_mono
          intro u hu; exact ⟨hu.2.1.le, hu.1⟩
      _ = ENNReal.ofReal t := by simp
  · calc ENNReal.ofReal t = volume (Set.Ioo 0 t) := by simp
      _ ≤ volume (Set.Iic t ∩ Set.Ioo 0 1) := by
          apply measure_mono
          intro u hu; exact ⟨hu.2.le, hu.1, lt_of_lt_of_le hu.2 h1⟩

instance unifLaw_isProb : IsProbabilityMeasure unifLaw := ⟨unifLaw_univ⟩

lemma law_map_fst (θ : Tuple X) (h : θ.WellFormed) : θ.law.map Prod.fst = θ.D := by
  obtain ⟨hf, hs, hD, hq⟩ := h
  unfold Tuple.law censoredLaw
  rw [Measure.map_map measurable_fst (measurable_reveal hf hs.1)]
  have : (Prod.fst ∘ reveal θ.f θ.s) = (Prod.fst ∘ Prod.fst) := by funext p; rfl
  have hQ : IsFiniteMeasure (noiseLaw θ.q) := ⟨by rw [noiseLaw_univ hq]; exact ENNReal.one_lt_top⟩
  rw [this, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    unifLaw_univ, one_smul, Measure.map_fst_prod, noiseLaw_univ hq, one_smul]

lemma isFiniteMeasure_law (θ : Tuple X) (h : θ.WellFormed) : IsFiniteMeasure θ.law := by
  have hD := h.2.2.1
  constructor
  have h1 : θ.law Set.univ = θ.D Set.univ := by
    rw [← law_map_fst θ h, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  rw [h1]; exact measure_lt_top _ _

lemma kernel_nonneg (θ : Tuple X) (h : θ.WellFormed) (p : X × ℝ) : 0 ≤ θ.kernel p := by
  unfold Tuple.kernel obsKernel
  exact mul_nonneg (h.2.1.2 _ _).1 (h.2.2.2.2.1 _)

lemma measurable_kernel (θ : Tuple X) (h : θ.WellFormed) : Measurable θ.kernel := by
  unfold Tuple.kernel obsKernel
  have hq : Measurable θ.q := h.2.2.2.1
  exact h.2.1.1.mul (hq.comp (measurable_snd.sub (h.1.comp measurable_fst)))

lemma obsPart_law (θ : Tuple X) (h : θ.WellFormed) :
    obsPart θ.law = (θ.D.prod volume).withDensity (fun p => ENNReal.ofReal (θ.kernel p)) := by
  obtain ⟨hf, hs, hD, hq⟩ := h
  have hQ : IsFiniteMeasure (noiseLaw θ.q) := ⟨by rw [noiseLaw_univ hq]; exact ENNReal.one_lt_top⟩
  have hU : IsFiniteMeasure unifLaw := ⟨by rw [unifLaw_univ]; exact ENNReal.one_lt_top⟩
  ext E hE
  rw [obsPart_apply _ hE, withDensity_apply _ hE]
  unfold Tuple.law censoredLaw
  have hmeas := measurable_reveal hf hs.1
  rw [Measure.map_apply hmeas ((measurable_G hE).inter measurableSet_N)]
  set T : Set (X × ℝ) := {a | (a.1, θ.f a.1 + a.2) ∈ E} with hT
  have hTm : MeasurableSet T :=
    (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)) hE
  set S : X × ℝ → ℝ := fun a => θ.s a.1 (θ.f a.1 + a.2) with hSdef
  have hSm : Measurable S :=
    hs.1.comp (measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd))
  have hset : reveal θ.f θ.s ⁻¹'
      ((fun z : X × Option ℝ => (z.1, z.2.getD 0)) ⁻¹' E ∩ {z | z.2 ≠ none}) =
      {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} := by
    ext p
    simp only [reveal, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, T, S]
    split_ifs with hc
    · simp [hc]
    · simp [hc]
  rw [hset]
  have hmeasset : MeasurableSet {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} :=
    (measurable_fst hTm).inter (measurableSet_le measurable_snd (hSm.comp measurable_fst))
  rw [Measure.prod_apply hmeasset]
  have hsec : ∀ a : X × ℝ, unifLaw (Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1}) =
      T.indicator (fun a => ENNReal.ofReal (S a)) a := by
    intro a
    by_cases ha : a ∈ T
    · rw [Set.indicator_of_mem ha]
      have : Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} = Set.Iic (S a) := by
        ext u; simp [ha]
      rw [this, unifLaw_Iic (hs.2 _ _).1 (hs.2 _ _).2]
    · rw [Set.indicator_of_notMem ha]
      have : Prod.mk a ⁻¹' {p : (X × ℝ) × ℝ | p.1 ∈ T ∧ p.2 ≤ S p.1} = ∅ := by
        ext u; simp [ha]
      rw [this, measure_empty]
  simp_rw [hsec]
  have hind : Measurable (T.indicator (fun a => ENNReal.ofReal (S a))) :=
    (ENNReal.measurable_ofReal.comp hSm).indicator hTm
  rw [lintegral_prod _ hind.aemeasurable]
  rw [← lintegral_indicator hE]
  have hk := measurable_kernel θ ⟨hf, hs, hD, hq⟩
  rw [lintegral_prod (E.indicator fun a => ENNReal.ofReal (θ.kernel a))
    (((ENNReal.measurable_ofReal.comp hk).indicator hE).aemeasurable)]
  apply lintegral_congr; intro x
  have hFm : Measurable (fun ξ => T.indicator (fun a => ENNReal.ofReal (S a)) (x, ξ)) :=
    hind.comp measurable_prodMk_left
  rw [noiseLaw, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable (fun t => ENNReal.ofReal (θ.q t)) from ENNReal.measurable_ofReal.comp hq.1) hFm]
  have htr := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun y => E.indicator (fun p => ENNReal.ofReal (θ.kernel p)) (x, y)) (θ.f x)
  beta_reduce at htr
  rw [← htr]
  apply lintegral_congr; intro ξ
  simp only [Pi.mul_apply, Function.comp]
  by_cases hm : (x, θ.f x + ξ) ∈ E
  · have hT' : (x, ξ) ∈ T := hm
    rw [Set.indicator_of_mem hT', Set.indicator_of_mem hm]
    simp only [Tuple.kernel, obsKernel, S, add_sub_cancel_left]
    rw [ENNReal.ofReal_mul (hs.2 _ _).1, mul_comm]
  · rw [Set.indicator_of_notMem (show (x, ξ) ∉ T from hm), Set.indicator_of_notMem hm, mul_zero]

lemma law_eq_of (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hD : θ.D = θ'.D)
    (hk : θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel) : θ.law = θ'.law := by
  haveI := isFiniteMeasure_law θ h
  haveI := isFiniteMeasure_law θ' h'
  apply measure_ext_of
  · rw [law_map_fst θ h, law_map_fst θ' h', hD]
  · rw [obsPart_law θ h, obsPart_law θ' h', ← hD]
    apply withDensity_congr_ae
    filter_upwards [hk] with p hp
    rw [hp]

lemma of_law_eq (θ θ' : Tuple X) (h : θ.WellFormed) (h' : θ'.WellFormed) (hl : θ.law = θ'.law) :
    θ.D = θ'.D ∧ θ.kernel =ᵐ[θ.D.prod volume] θ'.kernel := by
  have hD : θ.D = θ'.D := by rw [← law_map_fst θ h, ← law_map_fst θ' h', hl]
  refine ⟨hD, ?_⟩
  have hw := obsPart_law θ h
  rw [hl, obsPart_law θ' h', ← hD] at hw
  haveI : IsProbabilityMeasure θ.D := h.2.2.1
  have hm1 : AEMeasurable (fun p => ENNReal.ofReal (θ'.kernel p)) (θ.D.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_kernel θ' h')).aemeasurable
  have hm2 : AEMeasurable (fun p => ENNReal.ofReal (θ.kernel p)) (θ.D.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_kernel θ h)).aemeasurable
  have := (withDensity_eq_iff_of_sigmaFinite hm1 hm2).1 hw
  filter_upwards [this] with p hp
  have := congrArg ENNReal.toReal hp
  simp only [ENNReal.toReal_ofReal (kernel_nonneg θ h p),
    ENNReal.toReal_ofReal (kernel_nonneg θ' h' p)] at this
  exact this.symm

end L41

namespace TVL

variable {α : Type*} [MeasurableSpace α]

lemma bdd (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove (Set.range fun E : {E : Set α // MeasurableSet E} =>
      |(μ E.1).toReal - (ν E.1).toReal|) := by
  refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
  rintro _ ⟨E, rfl⟩
  have h1 : (μ E.1).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h2 : (ν E.1).toReal ≤ (ν Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h3 : 0 ≤ (μ E.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (ν E.1).toReal := ENNReal.toReal_nonneg
  simp only
  rw [abs_le]; constructor <;> linarith

lemma le_tvDist (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {E : Set α}
    (hE : MeasurableSet E) : |(μ E).toReal - (ν E).toReal| ≤ tvDist μ ν :=
  le_ciSup (bdd μ ν) (⟨E, hE⟩ : {E : Set α // MeasurableSet E})

lemma tvDist_le {μ ν : Measure α} {c : ℝ}
    (h : ∀ E, MeasurableSet E → |(μ E).toReal - (ν E).toReal| ≤ c) : tvDist μ ν ≤ c := by
  haveI : Nonempty {E : Set α // MeasurableSet E} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun E => h E.1 E.2

lemma tvDist_nonneg (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ tvDist μ ν :=
  (abs_nonneg _).trans (le_tvDist μ ν MeasurableSet.empty)

lemma tvDist_comm (μ ν : Measure α) : tvDist μ ν = tvDist ν μ := by
  unfold tvDist
  congr 1; funext E; rw [abs_sub_comm]

/-- Hahn-type comparison: `∫ h dD ≤ ∫ h dD' + (D B - D' B)` for some measurable `B`. -/
lemma lintegral_le_add_hahn (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    ∃ B, MeasurableSet B ∧ ∫⁻ x, h x ∂D ≤ ∫⁻ x, h x ∂D' + (D B - D' B) := by
  set ν := D + D'
  set f := D.rnDeriv ν
  set g := D'.rnDeriv ν
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have eD : ν.withDensity f = D :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right D')
  have eD' : ν.withDensity g = D' :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right' D)
  set B := {x | g x < f x}
  have hB : MeasurableSet B := measurableSet_lt hg hf
  refine ⟨B, hB, ?_⟩
  have hpt : ∀ x, h x * f x ≤ h x * g x + B.indicator (fun x => f x - g x) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have : f x = g x + (f x - g x) := (add_tsub_cancel_of_le (le_of_lt hx)).symm
      calc h x * f x = h x * g x + h x * (f x - g x) := by rw [← mul_add, ← this]
        _ ≤ h x * g x + (f x - g x) := by
            gcongr
            calc h x * (f x - g x) ≤ 1 * (f x - g x) := by gcongr; exact h1 x
              _ = f x - g x := one_mul _
    · rw [Set.indicator_of_notMem hx, add_zero]
      gcongr; exact not_lt.1 hx
  have hgfin : ∫⁻ x in B, g x ∂ν ≠ ⊤ := by
    rw [← withDensity_apply _ hB, eD']; exact measure_ne_top _ _
  calc ∫⁻ x, h x ∂D = ∫⁻ x, h x * f x ∂ν := by
        rw [← eD, lintegral_withDensity_eq_lintegral_mul _ hf hh]
        congr 1; funext x; simp [mul_comm]
    _ ≤ ∫⁻ x, (h x * g x + B.indicator (fun x => f x - g x) x) ∂ν := lintegral_mono hpt
    _ = ∫⁻ x, h x * g x ∂ν + ∫⁻ x, B.indicator (fun x => f x - g x) x ∂ν :=
        lintegral_add_left (hh.mul hg) _
    _ = ∫⁻ x, h x ∂D' + (D B - D' B) := by
        congr 1
        · rw [← eD', lintegral_withDensity_eq_lintegral_mul _ hg hh]
          congr 1; funext x; simp [mul_comm]
        · rw [lintegral_indicator hB, ← eD, ← eD', withDensity_apply _ hB, withDensity_apply _ hB]
          rw [lintegral_sub hg hgfin ((ae_restrict_iff' hB).2 (ae_of_all _ fun x hx => le_of_lt hx))]

lemma sub_le_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D'] {B : Set α}
    (hB : MeasurableSet B) : D B - D' B ≤ ENNReal.ofReal (tvDist D D') := by
  rw [tsub_le_iff_right]
  have h := le_tvDist D D' hB
  have h' : (D B).toReal ≤ tvDist D D' + (D' B).toReal := by
    have := le_abs_self ((D B).toReal - (D' B).toReal); linarith
  calc D B = ENNReal.ofReal (D B).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (tvDist D D' + (D' B).toReal) := ENNReal.ofReal_le_ofReal h'
    _ = ENNReal.ofReal (tvDist D D') + D' B := by
        rw [ENNReal.ofReal_add (tvDist_nonneg D D') ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma lintegral_le_add_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    ∫⁻ x, h x ∂D ≤ ∫⁻ x, h x ∂D' + ENNReal.ofReal (tvDist D D') := by
  obtain ⟨B, hB, hle⟩ := lintegral_le_add_hahn D D' hh h1
  exact hle.trans (by gcongr; exact sub_le_tv D D' hB)

lemma lintegral_ne_top_of_le_one (D : Measure α) [IsFiniteMeasure D] {h : α → ENNReal}
    (h1 : ∀ x, h x ≤ 1) : ∫⁻ x, h x ∂D ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_ne_top D Set.univ) ?_
  calc ∫⁻ x, h x ∂D ≤ ∫⁻ _, 1 ∂D := lintegral_mono h1
    _ = D Set.univ := by simp

/-- `|∫ h dD − ∫ h dD'| ≤ d_TV(D, D')` for measurable `h` with values in `[0, 1]`. -/
lemma abs_lintegral_sub_le_tv (D D' : Measure α) [IsFiniteMeasure D] [IsFiniteMeasure D']
    {h : α → ENNReal} (hh : Measurable h) (h1 : ∀ x, h x ≤ 1) :
    |(∫⁻ x, h x ∂D).toReal - (∫⁻ x, h x ∂D').toReal| ≤ tvDist D D' := by
  have fA := lintegral_ne_top_of_le_one D h1
  have fB := lintegral_ne_top_of_le_one D' h1
  have a1 := lintegral_le_add_tv D D' hh h1
  have a2 := lintegral_le_add_tv D' D hh h1
  rw [tvDist_comm D' D] at a2
  have b1 := (ENNReal.toReal_le_toReal fA (by finiteness)).2 a1
  have b2 := (ENNReal.toReal_le_toReal fB (by finiteness)).2 a2
  rw [ENNReal.toReal_add fB ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tvDist_nonneg D D')] at b1
  rw [ENNReal.toReal_add fA ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (tvDist_nonneg D D')] at b2
  rw [abs_le]; constructor <;> linarith

end TVL

namespace LB
open L41 TVL

/-- A "junk" centre: a measure with sets of arbitrarily large finite mass. -/
noncomputable def junk (d : ℕ) : Measure (Rd d × Option ℝ) :=
  (Measure.dirac (0 : Rd d)).prod ((volume : Measure ℝ).map some)

lemma measurableSet_image_some {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (some '' A : Set (Option ℝ)) := by
  show MeasurableSet (some ⁻¹' (some '' A))
  rwa [Set.preimage_image_eq _ (Option.some_injective ℝ)]

lemma junk_apply (d : ℕ) (t : ℝ) :
    junk d (Set.univ ×ˢ (some '' Set.Ioo 0 t)) = ENNReal.ofReal t := by
  rw [junk, Measure.prod_prod, Measure.map_apply measurable_some'
    (measurableSet_image_some measurableSet_Ioo), Set.preimage_image_eq _ (Option.some_injective ℝ)]
  simp

lemma tvDist_junk (d : ℕ) (C : Measure (Rd d × Option ℝ)) [IsFiniteMeasure C] :
    tvDist C (junk d) = 0 := by
  apply Real.iSup_of_not_bddAbove
  rintro ⟨M, hM⟩
  set t : ℝ := M + (C Set.univ).toReal + 1
  have hmeas : MeasurableSet (Set.univ ×ˢ (some '' Set.Ioo (0:ℝ) t) : Set (Rd d × Option ℝ)) :=
    MeasurableSet.univ.prod (measurableSet_image_some measurableSet_Ioo)
  have h := hM ⟨⟨_, hmeas⟩, rfl⟩
  simp only at h
  rw [junk_apply] at h
  have h0 : 0 ≤ M := le_trans (abs_nonneg _) (hM ⟨⟨∅, MeasurableSet.empty⟩, rfl⟩)
  have ht : 0 ≤ t := by positivity
  rw [ENNReal.toReal_ofReal ht] at h
  have hC : (C (Set.univ ×ˢ (some '' Set.Ioo (0:ℝ) t))).toReal ≤ (C Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have := neg_abs_le ((C (Set.univ ×ˢ (some '' Set.Ioo (0:ℝ) t))).toReal - t)
  linarith

lemma coverNum_le_one_of_finite (d : ℕ) (γ : ℝ) (H : Set (Measure (Rd d × Option ℝ)))
    (hH : ∀ C ∈ H, IsFiniteMeasure C) : coverNum tvDistE γ H ≤ 1 := by
  unfold coverNum
  refine le_trans (iInf₂_le ({junk d} : Finset _) ?_) (by simp)
  intro C hC
  refine ⟨junk d, Finset.mem_singleton_self _, ?_⟩
  haveI := hH C hC
  rw [tvDistE, tvDist_junk]
  simp

lemma one_le_coverNum {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) {H : Set α}
    (hne : H.Nonempty) : 1 ≤ coverNum dist γ H := by
  unfold coverNum
  refine le_iInf₂ fun C hC => ?_
  obtain ⟨h, hh⟩ := hne
  obtain ⟨c, hc, -⟩ := hC h hh
  exact_mod_cast Finset.card_pos.2 ⟨c, hc⟩

lemma coverNum_le_card {α : Type*} (dist : α → α → ENNReal) (γ : ℝ) {H : Set α} (C : Finset α)
    (hC : ∀ h ∈ H, ∃ c ∈ C, dist h c ≤ ENNReal.ofReal γ) : coverNum dist γ H ≤ C.card :=
  iInf₂_le C hC

end LB

end SelectionBiasReg

open SelectionBiasReg SelectionBiasReg.L41 SelectionBiasReg.LB in
theorem solution {d : ℕ} (ε σ η LQ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hη : 0 < η) (hη1 : η < 1) (hL : 0 < LQ) (μ : Measure (Rd d × ℝ)) [IsProbabilityMeasure μ]
    (F : Set (Rd d → ℝ)) (S : Set (Rd d → ℝ → ℝ)) (D : Set (Measure (Rd d))) (Q : Set (ℝ → ℝ))
    (hcl : ClassesWF F S D Q)
    (hF : coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F ≠ ⊤)
    (hS : coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S ≠ ⊤)
    (hD : coverNum tvDistE (η / 24 * ε) D ≠ ⊤)
    (hQ : coverNum tvDistQ (η * ε / 48) Q ≠ ⊤)
    (hA1 : Assumption1 F D Q μ σ LQ) :
    coverNum tvDistE ε (Tuple.law '' cartesian F S D Q) ≤
      coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) F *
        coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) S *
        coverNum tvDistE (η / 24 * ε) D * coverNum tvDistQ (η * ε / 48) Q := by
  rcases (cartesian F S D Q).eq_empty_or_nonempty with he | ⟨θ, hθ⟩
  · rw [he, Set.image_empty]
    refine le_trans (coverNum_le_card _ _ ∅ (by simp)) ?_
    simp
  · have hfin : ∀ C ∈ Tuple.law '' cartesian F S D Q, IsFiniteMeasure C := by
      rintro _ ⟨θ', hθ', rfl⟩
      exact isFiniteMeasure_law θ' ⟨hcl.1 _ hθ'.1, hcl.2.1 _ hθ'.2.1, hcl.2.2.1 _ hθ'.2.2.1,
        hcl.2.2.2 _ hθ'.2.2.2⟩
    refine le_trans (coverNum_le_one_of_finite d ε _ hfin) ?_
    have h1 := one_le_coverNum (l1Dist (μ.map Prod.fst)) (σ * η / (24 * LQ) * ε) ⟨_, hθ.1⟩
    have h2 := one_le_coverNum (l1DistSel μ) (σ ^ 2 * η * ε / 12) ⟨_, hθ.2.1⟩
    have h3 := one_le_coverNum tvDistE (η / 24 * ε) ⟨_, hθ.2.2.1⟩
    have h4 := one_le_coverNum tvDistQ (η * ε / 48) ⟨_, hθ.2.2.2⟩
    calc (1 : ℕ∞) = 1 * 1 * 1 * 1 := by simp
      _ ≤ _ := by gcongr
