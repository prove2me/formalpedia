-- Prove2me | solution 1 for TwoStageMatch.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:07:32.743317+00:00
-- url     : https://prove2.me/submissions/b99d7a15-3a34-494c-bda0-26c8e8085e57

import Mathlib
import Definitions.hex_d1.hex_9a.Def_TwoStageMatch_Supplement_Algorithm3

open TwoStageMatch
open TwoStageMatch.Supplement

/-- **Lemma 4** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.25). The optimal value of program
`𝒫^EAR` is at least `OPT_offline-MP`.

Stated on every joint matching/pricing instance whose second-stage value laws are atomless with
finite mean: some feasible point of `𝒫^EAR` (a fractional matching of `G`) has objective at least
`OPT_offline-MP`.

**Formalization Note.** "The optimal value is at least `OPT_offline-MP`" is stated as the
existence of a feasible point with objective at least `OPT_offline-MP` (the supremum is then at
least `OPT_offline-MP`; the proof constructs such a point). The threshold `T_i` of `𝒫^EAR` needs
atomless laws (see the correction in the natural-language statement). -/
theorem solution {D₁ D₂ S : Type*} [Fintype D₁] [Fintype D₂] [Fintype S] (I : MPInstance D₁ D₂ S)
    (hI : I.Regular) :
    ∃ x, IsFracMatching I.E Finset.univ Finset.univ x ∧ optOfflineMP I ≤ earObjective I x := by
      open MeasureTheory in
      focus
      classical
      have hth : ∀ i : D₂, ∀ q : ℝ, 0 < q → q ≤ 1 →
          ((I.F i : Measure ℝ) (Set.Ici (threshold (I.F i) q))).toReal = q := by
        intro i q hq0 hq1
        have h0 : (I.F i : Measure ℝ) (Set.Iio 0) = 0 := I.F_nonneg i
        haveI : NullSingletonClass (I.F i : Measure ℝ) := (hI i).1
        set μ : Measure ℝ := (I.F i : Measure ℝ) with hμ
        set f : ℝ → ℝ := fun t => (μ (Set.Ioi t)).toReal with hf
        have anti : ∀ t s, t ≤ s → f s ≤ f t := fun t s hts =>
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Ioi_subset_Ioi hts))
        have hne : q ≤ f (-1) := by
          have h1 : μ (Set.Iic (-1)) = 0 := measure_mono_null (fun x hx => by simp at hx ⊢; linarith) h0
          have : μ (Set.Ioi (-1)) = 1 := by
            rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h1]; simp
          simp [hf, this, hq1]
        have hbdd : ∃ t₀, f t₀ < q := by
          have hI : (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ := by
            ext x; simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
            obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hn⟩
          have hA : Antitone (fun n : ℕ => Set.Ioi (n : ℝ)) := fun a b hab =>
            Set.Ioi_subset_Ioi (by exact_mod_cast hab)
          have := hA.measure_iInter (μ := μ) (fun _ => measurableSet_Ioi.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
          rw [hI, measure_empty] at this
          have hlt : (⨅ n : ℕ, μ (Set.Ioi (n : ℝ))) < ENNReal.ofReal q := by
            rw [← this]; exact ENNReal.ofReal_pos.2 hq0
          obtain ⟨n, hn⟩ := iInf_lt_iff.1 hlt
          refine ⟨n, ?_⟩
          simp only [hf]
          exact (ENNReal.toReal_lt_of_lt_ofReal hn)
        obtain ⟨t₀, ht₀⟩ := hbdd
        set A := {t : ℝ | q ≤ (μ (Set.Ioi t)).toReal} with hA
        have hAne : A.Nonempty := ⟨-1, hne⟩
        have hAbdd : BddAbove A := ⟨t₀, fun t ht => by
          by_contra hc; push_neg at hc; have := anti _ _ hc.le; simp only [hA, Set.mem_setOf_eq] at ht; linarith⟩
        have hT : threshold μ q = sSup A := rfl
        set T := sSup A
        have h_gt : ∀ t, T < t → f t < q := fun t ht => by
          by_contra hc; push_neg at hc; exact absurd (le_csSup hAbdd hc) (not_le.2 ht)
        have h_lt : ∀ t, t < T → q ≤ f t := fun t ht => by
          obtain ⟨a, ha, hta⟩ := exists_lt_of_lt_csSup hAne ht
          exact le_trans ha (anti _ _ hta.le)
        have hpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
        have hup : μ (Set.Ioi T) ≤ ENNReal.ofReal q := by
          have hU : Set.Ioi T = ⋃ n : ℕ, Set.Ioi (T + 1 / ((n : ℝ) + 1)) := by
            ext x; simp only [Set.mem_Ioi, Set.mem_iUnion]; constructor
            · intro hx; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx); exact ⟨n, by linarith⟩
            · rintro ⟨n, hn⟩; have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith
          have hM : Monotone (fun n : ℕ => Set.Ioi (T + 1 / ((n : ℝ) + 1))) := fun a b hab =>
            Set.Ioi_subset_Ioi (by gcongr)
          rw [hU, hM.measure_iUnion]
          refine iSup_le fun n => ?_
          have := h_gt (T + 1 / ((n : ℝ) + 1)) (by linarith [hpos n])
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq0.le).2 this.le
        have hlow : ENNReal.ofReal q ≤ μ (Set.Ici T) := by
          have hU : Set.Ici T = ⋂ n : ℕ, Set.Ioi (T - 1 / ((n : ℝ) + 1)) := by
            ext x; simp only [Set.mem_Ici, Set.mem_Ioi, Set.mem_iInter]; constructor
            · intro hx n; have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              linarith
            · intro hx; by_contra hc; push_neg at hc
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hc); have := hx n; linarith
          have hM : Antitone (fun n : ℕ => Set.Ioi (T - 1 / ((n : ℝ) + 1))) := fun a b hab =>
            Set.Ioi_subset_Ioi (by gcongr)
          rw [hU, hM.measure_iInter (fun _ => measurableSet_Ioi.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
          refine le_iInf fun n => ?_
          have := h_lt (T - 1 / ((n : ℝ) + 1)) (by linarith [hpos n])
          exact ENNReal.ofReal_le_of_le_toReal this
        have heq : μ (Set.Ici T) = μ (Set.Ioi T) := by
          apply le_antisymm
          · calc μ (Set.Ici T) ≤ μ (Set.Ioi T ∪ {T}) := measure_mono (fun x hx => by
                    simp only [Set.mem_Ici] at hx; rcases hx.lt_or_eq with h | h
                    · exact Or.inl h
                    · exact Or.inr h.symm)
              _ ≤ μ (Set.Ioi T) + μ {T} := measure_union_le _ _
              _ = μ (Set.Ioi T) := by rw [measure_singleton, add_zero]
          · exact measure_mono Set.Ioi_subset_Ici_self
        rw [hT]
        have h1 : μ (Set.Ici T) = ENNReal.ofReal q := le_antisymm (heq ▸ hup) hlow
        rw [h1, ENNReal.toReal_ofReal hq0.le]
      have key : ∀ i : D₂, ∀ h : (D₂ → ℝ) → ℝ, Measurable h → (∀ v, 0 ≤ h v) → (∀ v, h v ≤ 1) →
          ∫ v, v i * h v ∂(valueLaw I) ≤
            condMean (I.F i) (threshold (I.F i) (∫ v, h v ∂(valueLaw I))) * ∫ v, h v ∂(valueLaw I) := by
        intro i h hm h0 h1
        set ν := valueLaw I with hν
        set μ : Measure ℝ := (I.F i : Measure ℝ) with hμ
        haveI : IsProbabilityMeasure ν := by rw [hν]; unfold valueLaw; infer_instance
        have hmp : MeasurePreserving (fun v : D₂ → ℝ => v i) ν μ :=
          measurePreserving_eval (μ := fun i => (I.F i : Measure ℝ)) i
        have hint_i : Integrable (fun v : D₂ → ℝ => v i) ν :=
          hmp.integrable_comp_of_integrable (hI i).2
        have hhint : Integrable h ν :=
          (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
            (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]; exact h1 v)
        have hvh : Integrable (fun v : D₂ → ℝ => v i * h v) ν :=
          hint_i.norm.mono' ((measurable_pi_apply i).mul hm).aestronglyMeasurable
            (ae_of_all _ fun v => by
              rw [norm_mul, Real.norm_eq_abs (h v), abs_of_nonneg (h0 v)]
              exact mul_le_of_le_one_right (norm_nonneg _) (h1 v))
        set q := ∫ v, h v ∂ν with hq
        have hq0 : 0 ≤ q := integral_nonneg h0
        rcases hq0.lt_or_eq with hqpos | hqz
        · have hq1 : q ≤ 1 := by
            calc q ≤ ∫ _v, (1:ℝ) ∂ν := integral_mono hhint (integrable_const _) h1
              _ = 1 := by simp
          set T := threshold μ q with hT
          have hTq := hth i q hqpos hq1
          have hpt : ∀ v : D₂ → ℝ, v i * h v ≤ (Set.Ici T).indicator (fun x => x) (v i) + T * h v
              - T * (Set.Ici T).indicator 1 (v i) := by
            intro v
            by_cases hv : T ≤ v i
            · simp only [Set.indicator_of_mem (show v i ∈ Set.Ici T from hv), Pi.one_apply]
              nlinarith [h1 v]
            · simp only [Set.indicator_of_notMem (show v i ∉ Set.Ici T from hv)]
              push_neg at hv; nlinarith [h0 v]
          have hI1 : Integrable (fun v : D₂ → ℝ => (Set.Ici T).indicator (fun x => x) (v i)) ν :=
            (hmp.integrable_comp_of_integrable ((hI i).2.indicator measurableSet_Ici))
          have hI2 : Integrable (fun v : D₂ → ℝ => (Set.Ici T).indicator 1 (v i)) ν :=
            (hmp.integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator measurableSet_Ici))
          have hcomp : ∀ g : ℝ → ℝ, Measurable g → ∫ v, g (v i) ∂ν = ∫ x, g x ∂μ := fun g hg => by
            rw [← integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable, hmp.map_eq]
          have e1 : ∫ v, (Set.Ici T).indicator (fun x => x) (v i) ∂ν = ∫ x in Set.Ici T, x ∂μ := by
            rw [hcomp ((Set.Ici T).indicator (fun x => x)) (measurable_id.indicator measurableSet_Ici),
              integral_indicator measurableSet_Ici]
          have e2 : ∫ v, (Set.Ici T).indicator 1 (v i) ∂ν = q := by
            rw [hcomp ((Set.Ici T).indicator 1) (measurable_one.indicator measurableSet_Ici),
              integral_indicator_one measurableSet_Ici]
            exact hTq
          have step : ∫ v, v i * h v ∂ν ≤ ∫ x in Set.Ici T, x ∂μ := by
            calc ∫ v, v i * h v ∂ν ≤ ∫ v, ((Set.Ici T).indicator (fun x => x) (v i) + T * h v
                    - T * (Set.Ici T).indicator 1 (v i)) ∂ν :=
                  integral_mono hvh ((hI1.add (hhint.const_mul T)).sub (hI2.const_mul T)) hpt
              _ = ∫ x in Set.Ici T, x ∂μ := by
                  have hA : Integrable (fun v : D₂ → ℝ => (Set.Ici T).indicator (fun x => x) (v i) + T * h v) ν :=
                    hI1.add (hhint.const_mul T)
                  rw [integral_sub hA (hI2.const_mul T),
                    integral_add hI1 (hhint.const_mul T), integral_const_mul, integral_const_mul, e1, e2]
                  ring
          have hcm : condMean μ T * q = ∫ x in Set.Ici T, x ∂μ := by
            unfold condMean
            rw [hTq]; field_simp
          rw [hcm]; exact step
        · have hz : h =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg h0 hhint).1 hqz.symm
          have : ∫ v, v i * h v ∂ν = 0 := by
            rw [integral_congr_ae (g := fun _ => (0:ℝ))]
            · simp
            · filter_upwards [hz] with v hv; simp [hv]
          rw [this, ← hqz, mul_zero]
      set ν := valueLaw I with hν
      haveI hνP : IsProbabilityMeasure ν := by rw [hν]; unfold valueLaw; infer_instance
      have hint_i : ∀ i : D₂, Integrable (fun v : D₂ → ℝ => v i) ν := fun i =>
        (measurePreserving_eval (μ := fun i => (I.F i : Measure ℝ)) i).integrable_comp_of_integrable (hI i).2
      set 𝓜 := matchings I.E (Finset.univ : Finset (D₁ ⊕ D₂)) (Finset.univ : Finset S) with h𝓜
      set L := 𝓜.toList with hL
      set W : (D₂ → ℝ) → Finset ((D₁ ⊕ D₂) × S) → ℝ :=
        fun v M => vwWeight (offlineWeight I v) I.w M with hWdef
      have hOW : ∀ d, Measurable (fun v : D₂ → ℝ => offlineWeight I v d) := by
        intro d; cases d with
        | inl i => simp only [offlineWeight, Sum.elim_inl]; exact measurable_const
        | inr i => simp only [offlineWeight, Sum.elim_inr]; exact measurable_pi_apply i
      have hWm : ∀ M, Measurable (fun v => W v M) := by
        intro M
        simp only [hWdef, vwWeight]
        exact Finset.measurable_sum _ fun e _ => (hOW e.1).add measurable_const
      have hex : ∀ v, ∃ k, k < L.length ∧ ∀ M ∈ 𝓜, W v M ≤ W v (L.getD k ∅) := by
        intro v
        obtain ⟨M₀, hM₀, hmax⟩ := Finset.exists_max_image 𝓜 (W v) (matchings_nonempty _ _ _)
        have : M₀ ∈ L := Finset.mem_toList.2 hM₀
        obtain ⟨k, hk, hkM⟩ := List.getElem_of_mem this
        refine ⟨k, hk, fun M hM => ?_⟩
        rw [List.getD_eq_getElem _ _ hk, hkM]; exact hmax M hM
      set idx : (D₂ → ℝ) → ℕ := fun v => Nat.find (hex v) with hidxdef
      have hidx : Measurable idx := by
        have hms : ∀ k, MeasurableSet {v : D₂ → ℝ | k < L.length ∧ ∀ M ∈ 𝓜, W v M ≤ W v (L.getD k ∅)} := by
          intro k
          have : {v : D₂ → ℝ | k < L.length ∧ ∀ M ∈ 𝓜, W v M ≤ W v (L.getD k ∅)} =
              {v | k < L.length} ∩ ⋂ M ∈ 𝓜, {v | W v M ≤ W v (L.getD k ∅)} := by
            ext v; simp
          rw [this]
          exact (MeasurableSet.const _).inter
            (Finset.measurableSet_biInter _ fun M _ => measurableSet_le (hWm M) (hWm _))
        convert measurable_find hex hms
      set sel : (D₂ → ℝ) → Finset ((D₁ ⊕ D₂) × S) := fun v => L.getD (idx v) ∅ with hseldef
      have hsel_spec : ∀ v, idx v < L.length ∧ ∀ M ∈ 𝓜, W v M ≤ W v (sel v) :=
        fun v => Nat.find_spec (hex v)
      have hsel_mem : ∀ v, sel v ∈ 𝓜 := by
        intro v
        have h1 := (hsel_spec v).1
        show L.getD (idx v) ∅ ∈ 𝓜
        rw [List.getD_eq_getElem _ _ h1]
        exact Finset.mem_toList.1 (List.getElem_mem h1)
      have hsel_match : ∀ v, IsMatching I.E Finset.univ Finset.univ (sel v) := by
        intro v; have := hsel_mem v; rw [h𝓜, matchings, Finset.mem_filter] at this; exact this.2
      have hsel_max : ∀ v, maxVWMatch I.E (offlineWeight I v) I.w Finset.univ Finset.univ = W v (sel v) := by
        intro v
        apply le_antisymm
        · exact Finset.sup'_le _ _ fun M hM => (hsel_spec v).2 M hM
        · exact Finset.le_sup' (f := vwWeight (offlineWeight I v) I.w) (hsel_mem v)
      set χ : D₁ ⊕ D₂ → S → (D₂ → ℝ) → ℝ := fun d j v => if (d, j) ∈ sel v then 1 else 0 with hχdef
      have hχm : ∀ d j, Measurable (χ d j) := fun d j =>
        (measurable_from_nat (f := fun k => if (d, j) ∈ L.getD k ∅ then (1:ℝ) else 0)).comp hidx
      have hχ0 : ∀ d j v, 0 ≤ χ d j v := fun d j v => by simp only [hχdef]; split_ifs <;> norm_num
      have hχ1 : ∀ d j v, χ d j v ≤ 1 := fun d j v => by simp only [hχdef]; split_ifs <;> norm_num
      have hχi : ∀ d j, Integrable (χ d j) ν := fun d j =>
        (integrable_const (1:ℝ)).mono' (hχm d j).aestronglyMeasurable
          (ae_of_all _ fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 d j v)]; exact hχ1 d j v)
      have hrow : ∀ v d, ∑ j, χ d j v ≤ 1 := by
        intro v d
        simp only [hχdef]
        rw [Finset.sum_boole]
        have : (Finset.univ.filter fun j => (d, j) ∈ sel v).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have := (hsel_match v).2.1 _ ha _ hb rfl
          simpa using this
        exact_mod_cast this
      have hcol : ∀ v j, ∑ d, χ d j v ≤ 1 := by
        intro v j
        simp only [hχdef]
        rw [Finset.sum_boole]
        have : (Finset.univ.filter fun d => (d, j) ∈ sel v).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have := (hsel_match v).2.2 _ ha _ hb rfl
          simpa using this
        exact_mod_cast this
      refine ⟨fun d j => ∫ v, χ d j v ∂ν, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro d j; exact integral_nonneg (hχ0 d j)
      · intro d j hne
        refine ⟨?_, Finset.mem_univ _, Finset.mem_univ _⟩
        by_contra hE
        apply hne
        have : ∀ v, χ d j v = 0 := by
          intro v; simp only [hχdef]
          rw [if_neg]
          intro hm; exact hE ((hsel_match v).1 _ hm).1
        simp [this]
      · intro d
        rw [← integral_finset_sum _ fun j _ => hχi d j]
        calc ∫ v, ∑ j, χ d j v ∂ν ≤ ∫ _v, (1:ℝ) ∂ν :=
              integral_mono (integrable_finset_sum _ fun j _ => hχi d j) (integrable_const _) (hrow · d)
          _ = 1 := by simp
      · intro j
        rw [← integral_finset_sum _ fun d _ => hχi d j]
        calc ∫ v, ∑ d, χ d j v ∂ν ≤ ∫ _v, (1:ℝ) ∂ν :=
              integral_mono (integrable_finset_sum _ fun d _ => hχi d j) (integrable_const _) (hcol · j)
          _ = 1 := by simp
      · have gen : ∀ (f : (D₁ ⊕ D₂) × S → ℝ) (M : Finset ((D₁ ⊕ D₂) × S)),
            ∑ e ∈ M, f e = ∑ d, ∑ j, (if (d, j) ∈ M then (1:ℝ) else 0) * f (d, j) := by
          intro f M
          rw [← Fintype.sum_prod_type' (f := fun d j => (if (d, j) ∈ M then (1:ℝ) else 0) * f (d, j))]
          simp only [Prod.mk.eta, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        have hWexp : ∀ v, W v (sel v) = (∑ i : D₁, I.ŵ₁ i * ∑ j, χ (Sum.inl i) j v) +
            (∑ i : D₂, v i * ∑ j, χ (Sum.inr i) j v) + ∑ j, I.w j * ∑ d, χ d j v := by
          intro v
          simp only [hWdef, vwWeight]
          rw [gen _ (sel v)]
          simp only [mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun d j => (if (d, j) ∈ sel v then (1:ℝ) else 0) * I.w j)]
          simp only [Fintype.sum_sum_type, offlineWeight, Sum.elim_inl, Sum.elim_inr, hχdef,
            Finset.mul_sum]
          congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        have hsum1 : ∀ i : D₂, Measurable (fun v => ∑ j, χ (Sum.inr i) j v) := fun i =>
          Finset.measurable_sum _ fun j _ => hχm _ j
        have hB : ∀ i : D₂, Integrable (fun v => v i * ∑ j, χ (Sum.inr i) j v) ν := fun i =>
          (hint_i i).norm.mono' ((measurable_pi_apply i).mul (hsum1 i)).aestronglyMeasurable
            (ae_of_all _ fun v => by
              rw [norm_mul, Real.norm_eq_abs (∑ j, χ (Sum.inr i) j v),
                abs_of_nonneg (Finset.sum_nonneg fun j _ => hχ0 _ j v)]
              exact mul_le_of_le_one_right (norm_nonneg _) (hrow v _))
        have hAi : Integrable (fun v => ∑ i : D₁, I.ŵ₁ i * ∑ j, χ (Sum.inl i) j v) ν :=
          integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun j _ => hχi _ j).const_mul _
        have hBi : Integrable (fun v => ∑ i : D₂, v i * ∑ j, χ (Sum.inr i) j v) ν :=
          integrable_finset_sum _ fun i _ => hB i
        have hCi : Integrable (fun v => ∑ j, I.w j * ∑ d, χ d j v) ν :=
          integrable_finset_sum _ fun j _ => (integrable_finset_sum _ fun d _ => hχi d j).const_mul _
        have eA : ∫ v, (∑ i : D₁, I.ŵ₁ i * ∑ j, χ (Sum.inl i) j v) ∂ν =
            ∑ i : D₁, I.ŵ₁ i * ∑ j, ∫ v, χ (Sum.inl i) j v ∂ν := by
          rw [integral_finset_sum _ fun i _ => (integrable_finset_sum _ fun j _ => hχi _ j).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_finset_sum _ fun j _ => hχi _ j]
        have eC : ∫ v, (∑ j, I.w j * ∑ d, χ d j v) ∂ν = ∑ j, I.w j * ∑ d, ∫ v, χ d j v ∂ν := by
          rw [integral_finset_sum _ fun j _ => (integrable_finset_sum _ fun d _ => hχi d j).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_const_mul, integral_finset_sum _ fun d _ => hχi d j]
        have eB : ∫ v, (∑ i : D₂, v i * ∑ j, χ (Sum.inr i) j v) ∂ν ≤
            ∑ i : D₂, condMean (I.F i) (threshold (I.F i) (∑ j, ∫ v, χ (Sum.inr i) j v ∂ν)) *
              ∑ j, ∫ v, χ (Sum.inr i) j v ∂ν := by
          rw [integral_finset_sum _ fun i _ => hB i]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← integral_finset_sum _ fun j _ => hχi _ j]
          exact key i _ (hsum1 i) (fun v => Finset.sum_nonneg fun j _ => hχ0 _ j v) (fun v => hrow v _)
        have hopt : optOfflineMP I = ∫ v, ((∑ i : D₁, I.ŵ₁ i * ∑ j, χ (Sum.inl i) j v) +
            (∑ i : D₂, v i * ∑ j, χ (Sum.inr i) j v) + ∑ j, I.w j * ∑ d, χ d j v) ∂ν := by
          unfold optOfflineMP
          rw [← hν]
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          simp only
          rw [hsel_max, hWexp]
        have hAB : Integrable (fun v => (∑ i : D₁, I.ŵ₁ i * ∑ j, χ (Sum.inl i) j v) +
            (∑ i : D₂, v i * ∑ j, χ (Sum.inr i) j v)) ν := hAi.add hBi
        rw [hopt, integral_add hAB hCi, integral_add hAi hBi, eA, eC]
        unfold earObjective demandLoad supplyLoad
        linarith [eB]
