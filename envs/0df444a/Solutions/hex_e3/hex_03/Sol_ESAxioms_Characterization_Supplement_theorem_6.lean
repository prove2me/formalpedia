-- Prove2me | solution 1 for ESAxioms.Characterization.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:28:31.095493+00:00
-- url     : https://prove2.me/submissions/a6b19fa0-a1a4-4fb9-b9e4-ed0a02dd6d96

import Mathlib
import Definitions.hex_a1.hex_03.Def_ESAxioms_Characterization_Setting

open MeasureTheory ProbabilityTheory TailRiskSharing.VaRConv

open ESAxioms
open ESAxioms.Characterization

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : IsAtomless P) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ {n : ℕ} (Xs : Fin n → Ω → ℝ), (∀ i, Measurable (Xs i)) → IsPConcentrated P p Xs →
      VaR P p (fun ω => ∑ i, Xs i ω) ≤ ∑ i, VaR P p (Xs i) ∧
      ∑ i, VaR P p (Xs i) ≤ ∑ i, VaRR P (1 - p) (Xs i) ∧
      ∑ i, VaRR P (1 - p) (Xs i) ≤ VaRR P (1 - p) (fun ω => ∑ i, Xs i ω)) ∧
    (∃ (n : ℕ) (Xs : Fin n → Ω → ℝ), (∀ i, Xs i ∈ L1 P) ∧ IsPConcentrated P p Xs ∧
      VaR P p (fun ω => ∑ i, Xs i ω) < ∑ i, VaR P p (Xs i)) ∧
    (∃ (n : ℕ) (Xs : Fin n → Ω → ℝ), (∀ i, Xs i ∈ L1 P) ∧ IsPConcentrated P p Xs ∧
      ∑ i, VaR P p (Xs i) < ∑ i, VaRR P (1 - p) (Xs i)) ∧
    (∃ (n : ℕ) (Xs : Fin n → Ω → ℝ), (∀ i, Xs i ∈ L1 P) ∧ IsPConcentrated P p Xs ∧
      ∑ i, VaRR P (1 - p) (Xs i) < VaRR P (1 - p) (fun ω => ∑ i, Xs i ω)) ∧
    ¬ IsPAdditive P p (L1 P) (VaR P p) := by
      obtain ⟨hp0, hp1⟩ := hp
      have hpp : (1:ℝ) - (1 - p) = p := by ring
      have hVaR : ∀ X, VaR P p X = sInf {x | p ≤ distFn P X x} := by
        intro X; simp only [VaR, VaRL, hpp]
      have hVaRR : ∀ X, VaRR P (1 - p) X = sInf {x | p < distFn P X x} := by
        intro X; simp only [VaRR, hpp]
      have hFc : ∀ X : Ω → ℝ, Measurable X → ∀ x, distFn P X x = cdf (P.map X) x := by
        intro X hX x
        haveI := Measure.isProbabilityMeasure_map (μ := P) hX.aemeasurable
        rw [cdf_eq_real, map_measureReal_apply hX measurableSet_Iic]; rfl
      have hmono : ∀ X : Ω → ℝ, ∀ x y, x ≤ y → distFn P X x ≤ distFn P X y := by
        intro X x y hxy
        exact measureReal_mono (fun ω (h : X ω ≤ x) => le_trans h hxy)
      have hbdd : ∀ X : Ω → ℝ, Measurable X → BddBelow {x | p ≤ distFn P X x} := by
        intro X hX
        have h := tendsto_cdf_atBot (P.map X)
        obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 ((tendsto_order.1 h).2 p hp0)
        refine ⟨a, fun x hx => ?_⟩
        by_contra hlt
        have := ha x (le_of_lt (not_le.1 hlt))
        rw [Set.mem_setOf_eq, hFc X hX] at hx
        linarith
      have hne : ∀ X : Ω → ℝ, Measurable X → ∃ x, p < distFn P X x := by
        intro X hX
        have h := tendsto_cdf_atTop (P.map X)
        obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 h).1 p hp1)
        exact ⟨a, by rw [hFc X hX]; exact ha a le_rfl⟩
      have hright : ∀ X : Ω → ℝ, Measurable X → p ≤ distFn P X (sInf {x | p ≤ distFn P X x}) := by
        intro X hX
        set q := sInf {x | p ≤ distFn P X x}
        have hc := ((cdf (P.map X)).right_continuous q).mono (Set.Ioi_subset_Ici_self)
        rw [hFc X hX]
        refine ge_of_tendsto hc.tendsto ?_
        refine eventually_nhdsWithin_of_forall (fun x (hx : q < x) => ?_)
        obtain ⟨⟨y, hy⟩⟩ : Nonempty {x | p ≤ distFn P X x} := by
          obtain ⟨y, hy⟩ := hne X hX; exact ⟨⟨y, le_of_lt hy⟩⟩
        obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt ⟨y, hy⟩ hx
        rw [← hFc X hX]
        exact le_trans hs (hmono X s x hsx.le)
      have hT : ∀ X : Ω → ℝ, ∀ A, IsTailEvent P X A → ∀ c,
          P (Aᶜ \ {ω | X ω ≤ c}) = 0 ∨ P (A ∩ {ω | X ω ≤ c}) = 0 := by
        intro X A hA c
        by_cases h0 : P (Aᶜ \ {ω | X ω ≤ c}) = 0
        · exact Or.inl h0
        right
        have h' := Measure.ae_ae_of_ae_prod hA.2.2.2
        have key : ∀ᵐ ω ∂P, ω ∈ A → c < X ω := by
          filter_upwards [h'] with ω hω hωA
          by_contra hle; push_neg at hle
          apply h0
          rw [ae_iff] at hω
          refine measure_mono_null (fun ω' hω' => ?_) hω
          have h2 : ¬ X ω' ≤ c := hω'.2
          intro hcon
          exact absurd (hcon hωA hω'.1) (not_le.2 (lt_of_le_of_lt hle (not_le.1 h2)))
        rw [ae_iff] at key
        refine measure_mono_null (fun ω hω => ?_) key
        intro hcon
        exact absurd (hcon hω.1) (not_lt.2 hω.2)
      have hmeasle : ∀ X : Ω → ℝ, Measurable X → ∀ c, MeasurableSet {ω | X ω ≤ c} :=
        fun X hX c => measurableSet_le hX measurable_const
      have hreal0 : ∀ s : Set Ω, P s = 0 → P.real s = 0 := by
        intro s hs; simp [measureReal_def, hs]
      have hrealpos : ∀ s : Set Ω, P s ≠ 0 → 0 < P.real s := by
        intro s hs; exact ENNReal.toReal_pos hs (measure_ne_top _ _)
      refine ⟨?_, ?_⟩
      · intro n Xs hXs hconc
        obtain ⟨A, hA⟩ := hconc
        have hSm : Measurable (fun ω => ∑ i, Xs i ω) := Finset.measurable_sum _ (fun i _ => hXs i)
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          refine ⟨?_, le_rfl, ?_⟩
          · rw [hVaR]
            apply csInf_le (hbdd _ hSm)
            show p ≤ P.real {ω | (∑ i : Fin 0, Xs i ω) ≤ 0}
            simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl, Set.setOf_true,
              probReal_univ]
            linarith
          · rw [hVaRR]
            obtain ⟨x0, hx0⟩ := hne _ hSm
            apply le_csInf ⟨x0, hx0⟩
            intro x hx
            by_contra hlt
            push_neg at hlt
            have : P.real {ω | (∑ i : Fin 0, Xs i ω) ≤ x} = 0 := by
              simp only [Finset.univ_eq_empty, Finset.sum_empty]
              have : {ω : Ω | (0:ℝ) ≤ x} = ∅ := by ext ω; simp [hlt]
              rw [this]; simp
            have hx' : p < P.real {ω | (∑ i : Fin 0, Xs i ω) ≤ x} := hx
            linarith
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hAm : MeasurableSet A := (hA 0).1.1
        have hAP : P.real A = 1 - p := (hA 0).2
        have hAc : P.real Aᶜ = p := by rw [probReal_compl_eq_one_sub hAm, hAP]; ring
        set q := fun i => sInf {x | p ≤ distFn P (Xs i) x} with hqdef
        set r := fun i => sInf {x | p < distFn P (Xs i) x} with hrdef
        have hq0 : ∀ i, P (Aᶜ \ {ω | Xs i ω ≤ q i}) = 0 := by
          intro i
          by_contra hne0
          have h := (hT (Xs i) A (hA i).1 (q i)).resolve_left hne0
          have h1 : distFn P (Xs i) (q i) ≤ P.real (A ∩ {ω | Xs i ω ≤ q i}) +
              P.real (Aᶜ ∩ {ω | Xs i ω ≤ q i}) := by
            refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
            intro ω hω
            by_cases hωA : ω ∈ A
            · exact Or.inl ⟨hωA, hω⟩
            · exact Or.inr ⟨hωA, hω⟩
          have h2 := measureReal_inter_add_diff (μ := P) (s := Aᶜ) (hmeasle _ (hXs i) (q i))
          have h3 := hrealpos _ hne0
          have h4 := hreal0 _ h
          have h5 := hright (Xs i) (hXs i)
          have h6 : distFn P (Xs i) (q i) = distFn P (Xs i) (sInf {x | p ≤ distFn P (Xs i) x}) := rfl
          linarith
        have hr0 : ∀ i, ∀ c < r i, P (A ∩ {ω | Xs i ω ≤ c}) = 0 := by
          intro i c hc
          by_contra hne0
          have h := (hT (Xs i) A (hA i).1 c).resolve_right hne0
          have hFc' : distFn P (Xs i) c ≤ p := by
            by_contra hlt; push_neg at hlt
            have : r i ≤ c := csInf_le ((hbdd _ (hXs i)).mono (show {x | p < distFn P (Xs i) x} ⊆ {x | p ≤ distFn P (Xs i) x} from fun x hx => Set.mem_setOf.2 (le_of_lt (Set.mem_setOf.1 hx)))) hlt
            linarith
          have h1 : P.real (A ∩ {ω | Xs i ω ≤ c}) + P.real (Aᶜ ∩ {ω | Xs i ω ≤ c})
              ≤ distFn P (Xs i) c := by
            rw [← measureReal_union]
            · refine measureReal_mono ?_ (measure_ne_top P _)
              intro ω hω
              rcases hω with hω | hω
              · exact hω.2
              · exact hω.2
            · exact Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
            · exact hAm.compl.inter (hmeasle _ (hXs i) c)
          have h2 := measureReal_inter_add_diff (μ := P) (s := Aᶜ) (hmeasle _ (hXs i) c)
          have h3 := hrealpos _ hne0
          have h4 := hreal0 _ h
          linarith
        refine ⟨?_, ?_, ?_⟩
        · rw [hVaR]
          have hsum : ∑ i, VaR P p (Xs i) = ∑ i, q i := by simp only [hVaR, hqdef]
          rw [hsum]
          apply csInf_le (hbdd _ hSm)
          show p ≤ P.real {ω | (∑ i, Xs i ω) ≤ ∑ i, q i}
          have hsub : Aᶜ ⊆ {ω | (∑ i, Xs i ω) ≤ ∑ i, q i} ∪ ⋃ i, (Aᶜ \ {ω | Xs i ω ≤ q i}) := by
            intro ω hω
            by_cases hall : ∀ i, Xs i ω ≤ q i
            · exact Or.inl (Finset.sum_le_sum (fun i _ => hall i))
            · push_neg at hall
              obtain ⟨i, hi⟩ := hall
              exact Or.inr (Set.mem_iUnion.2 ⟨i, hω, not_le.2 hi⟩)
          have hnull := hreal0 _ (measure_iUnion_null hq0)
          have := le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_union_le _ _)
          linarith
        · simp only [hVaR, hVaRR]
          refine Finset.sum_le_sum (fun i _ => ?_)
          obtain ⟨x0, hx0⟩ := hne _ (hXs i)
          exact csInf_le_csInf (hbdd _ (hXs i)) ⟨x0, hx0⟩ (show {x | p < distFn P (Xs i) x} ⊆ {x | p ≤ distFn P (Xs i) x} from fun x hx => Set.mem_setOf.2 (le_of_lt (Set.mem_setOf.1 hx)))
        · rw [hVaRR]
          have hsum : ∑ i, VaRR P (1 - p) (Xs i) = ∑ i, r i := by simp only [hVaRR, hrdef]
          rw [hsum]
          obtain ⟨x0, hx0⟩ := hne _ hSm
          apply le_csInf ⟨x0, hx0⟩
          intro y hy
          by_contra hlt
          push_neg at hlt
          set δ := ((∑ i, r i) - y) / ((m:ℝ) + 1) with hδ
          have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
          have hsumδ : ∑ i, (r i - δ) = y := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, hδ]
            push_cast
            field_simp
            ring
          have hsub : {ω | (∑ i, Xs i ω) ≤ y} ⊆ Aᶜ ∪ ⋃ i, (A ∩ {ω | Xs i ω ≤ r i - δ}) := by
            intro ω hω
            by_cases hωA : ω ∈ A
            · right
              by_contra hno
              simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, not_exists,
                not_and, not_le] at hno
              have : ∑ i, (r i - δ) < ∑ i, Xs i ω :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hno i hωA)
              have hω' : (∑ i, Xs i ω) ≤ y := hω
              linarith
            · exact Or.inl hωA
          have hnull := hreal0 _ (measure_iUnion_null (fun i => hr0 i (r i - δ) (by linarith)))
          have := le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_union_le _ _)
          have hy' : p < P.real {ω | (∑ i, Xs i ω) ≤ y} := hy
          linarith
      have hrealpos' : ∀ s : Set Ω, 0 < P.real s → 0 < P s := by
        intro s hs
        refine pos_iff_ne_zero.2 (fun h0 => ?_)
        have := hreal0 s h0; linarith
      have hhalf : ∀ s, MeasurableSet s → 0 < P.real s →
          ∃ u ⊆ s, MeasurableSet u ∧ 0 < P.real u ∧ P.real u ≤ P.real s / 2 := by
        intro s hs hpos
        obtain ⟨t, hts, htm, ht0, hts'⟩ := hP s hs (hrealpos' s hpos)
        have ht0' : 0 < P.real t := hrealpos t (ne_of_gt ht0)
        have hlt : P.real t < P.real s :=
          (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top P _)).2 hts'
        have hdiff : P.real (s \ t) = P.real s - P.real t := measureReal_diff hts htm
        by_cases hc : P.real t ≤ P.real s / 2
        · exact ⟨t, hts, htm, ht0', hc⟩
        · exact ⟨s \ t, Set.diff_subset, hs.diff htm, by linarith, by linarith⟩
      have hsmall : ∀ s, MeasurableSet s → 0 < P.real s → ∀ ε : ℝ, 0 < ε →
          ∃ u ⊆ s, MeasurableSet u ∧ 0 < P.real u ∧ P.real u ≤ ε := by
        intro s hs hpos ε hε
        have hn : ∀ n : ℕ, ∃ u ⊆ s, MeasurableSet u ∧ 0 < P.real u ∧ P.real u ≤ P.real s / 2 ^ n := by
          intro n
          induction n with
          | zero => exact ⟨s, le_rfl, hs, hpos, by simp⟩
          | succ k ih =>
            obtain ⟨u, hus, hum, hu0, huk⟩ := ih
            obtain ⟨v, hvu, hvm, hv0, hvu'⟩ := hhalf u hum hu0
            refine ⟨v, hvu.trans hus, hvm, hv0, ?_⟩
            rw [pow_succ]
            calc P.real v ≤ P.real u / 2 := hvu'
              _ ≤ (P.real s / 2 ^ k) / 2 := by linarith
              _ = P.real s / (2 ^ k * 2) := by rw [div_div]
        obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
        obtain ⟨u, hus, hum, hu0, hun⟩ := hn n
        refine ⟨u, hus, hum, hu0, le_trans hun ?_⟩
        have h1 : P.real s ≤ 1 := measureReal_le_one
        have h2 : P.real s / 2 ^ n ≤ 1 / 2 ^ n := by
          apply div_le_div_of_nonneg_right h1 (by positivity)
        rw [one_div_pow] at hn'
        linarith
      have hSier : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ A, MeasurableSet A ∧ P.real A = t := by
        intro t ht0 ht1
        have step : ∀ A : Set Ω, ∃ B, MeasurableSet B ∧ B ⊆ Aᶜ ∧ (P.real A ≤ t →
            P.real A + P.real B ≤ t ∧ ∀ C, MeasurableSet C → C ⊆ Aᶜ → P.real A + P.real C ≤ t →
              P.real C ≤ 2 * P.real B) := by
          intro A
          by_cases hA : P.real A ≤ t
          swap
          · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, fun h => absurd h hA⟩
          set Sset := {x : ℝ | ∃ C, MeasurableSet C ∧ C ⊆ Aᶜ ∧ P.real A + P.real C ≤ t ∧ x = P.real C}
            with hSset
          have hSne : Sset.Nonempty := ⟨0, ∅, MeasurableSet.empty, Set.empty_subset _, by simpa using hA,
            by simp⟩
          have hSbdd : BddAbove Sset := ⟨1, by
            rintro x ⟨C, -, -, -, rfl⟩
            exact measureReal_le_one⟩
          by_cases hδ : sSup Sset ≤ 0
          · refine ⟨∅, MeasurableSet.empty, Set.empty_subset _, fun _ => ⟨by simpa using hA, ?_⟩⟩
            intro C hCm hCs hCt
            have := le_csSup hSbdd ⟨C, hCm, hCs, hCt, rfl⟩
            simp only [measureReal_empty, mul_zero]
            linarith
          · push_neg at hδ
            obtain ⟨x, ⟨C, hCm, hCs, hCt, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hSne (half_lt_self hδ)
            refine ⟨C, hCm, hCs, fun _ => ⟨hCt, ?_⟩⟩
            intro C' hC'm hC's hC't
            have := le_csSup hSbdd ⟨C', hC'm, hC's, hC't, rfl⟩
            linarith
        choose next hnextm hnextsub hnext using step
        let seq : ℕ → Set Ω := fun n => Nat.rec (motive := fun _ => Set Ω) ∅ (fun _ A => A ∪ next A) n
        have hseqs : ∀ n, seq (n+1) = seq n ∪ next (seq n) := fun n => rfl
        have hseqm : ∀ n, MeasurableSet (seq n) := by
          intro n
          induction n with
          | zero => exact MeasurableSet.empty
          | succ k ih => rw [hseqs]; exact ih.union (hnextm _)
        have hadd : ∀ n, P.real (seq (n+1)) = P.real (seq n) + P.real (next (seq n)) := by
          intro n
          rw [hseqs]
          exact measureReal_union (Set.disjoint_of_subset_right (hnextsub _) disjoint_compl_right)
            (hnextm _)
        have hseqt : ∀ n, P.real (seq n) ≤ t := by
          intro n
          induction n with
          | zero => show P.real ∅ ≤ t; simpa using ht0
          | succ k ih => rw [hadd]; exact (hnext (seq k) ih).1
        have hmono' : Monotone seq := monotone_nat_of_le_succ (fun n => by
          rw [hseqs]; exact Set.subset_union_left)
        set U := ⋃ n, seq n with hU
        have hg : Filter.Tendsto (fun n => P.real (seq n)) Filter.atTop (nhds (P.real U)) :=
          (ENNReal.tendsto_toReal (measure_ne_top P U)).comp (tendsto_measure_iUnion_atTop hmono')
        have hUt : P.real U ≤ t := le_of_tendsto' hg hseqt
        have hB0 : Filter.Tendsto (fun n => P.real (next (seq n))) Filter.atTop (nhds 0) := by
          have h := (hg.comp (Filter.tendsto_add_atTop_nat 1)).sub hg
          rw [sub_self] at h
          refine h.congr (fun n => ?_)
          simp only [Function.comp, hadd]; ring
        refine ⟨U, MeasurableSet.iUnion hseqm, ?_⟩
        by_contra hne'
        have hlt : P.real U < t := lt_of_le_of_ne hUt hne'
        have hUm : MeasurableSet U := MeasurableSet.iUnion hseqm
        have hUc : 0 < P.real Uᶜ := by rw [probReal_compl_eq_one_sub hUm]; linarith
        obtain ⟨C, hCs, hCm, hC0, hCε⟩ := hsmall Uᶜ hUm.compl hUc (t - P.real U) (by linarith)
        have hall : ∀ n, P.real C ≤ 2 * P.real (next (seq n)) := by
          intro n
          have hsub : seq n ⊆ U := Set.subset_iUnion seq n
          refine (hnext (seq n) (hseqt n)).2 C hCm (hCs.trans (Set.compl_subset_compl.2 hsub)) ?_
          have := measureReal_mono hsub (measure_ne_top P U)
          linarith
        have := ge_of_tendsto' (hB0.const_mul 2) hall
        simp only [mul_zero] at this
        linarith
      obtain ⟨A, hAm, hAP⟩ := hSier (1 - p) (by linarith) (by linarith)
      have hAc : P.real Aᶜ = p := by rw [probReal_compl_eq_one_sub hAm, hAP]; ring
      obtain ⟨B, hBA, hBm, hB0, hBlt⟩ := hP Aᶜ hAm.compl (hrealpos' _ (by rw [hAc]; exact hp0))
      have hBr : 0 < P.real B := hrealpos B (ne_of_gt hB0)
      have hBr' : P.real B < p := by
        rw [← hAc]; exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top P _)).2 hBlt
      have hCr : P.real (Aᶜ \ B) = p - P.real B := by rw [measureReal_diff hBA hBm, hAc]
      obtain ⟨D, hDA, hDm, hD0, hDlt⟩ := hP A hAm (hrealpos' _ (by rw [hAP]; linarith))
      have hDr : 0 < P.real D := hrealpos D (ne_of_gt hD0)
      have hDr' : P.real D < 1 - p := by
        rw [← hAP]; exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) (measure_ne_top P _)).2 hDlt
      have hEr : P.real (A \ D) = 1 - p - P.real D := by rw [measureReal_diff hDA hDm, hAP]
      have hAcD : P.real (Aᶜ ∪ D) = p + P.real D := by
        rw [measureReal_union (Set.disjoint_of_subset_right hDA disjoint_compl_left) hDm, hAc]
      have hAcE : P.real (Aᶜ ∪ (A \ D)) = p + (1 - p - P.real D) := by
        rw [measureReal_union (Set.disjoint_of_subset_right Set.diff_subset disjoint_compl_left)
          (hAm.diff hDm), hAc, hEr]
      classical
      obtain ⟨X1, hX1⟩ : ∃ X1 : Ω → ℝ, X1 = fun ω =>
          if ω ∈ A then (if ω ∈ D then 2 else 3) else (if ω ∈ B then 1 else 0) := ⟨_, rfl⟩
      obtain ⟨X2, hX2⟩ : ∃ X2 : Ω → ℝ, X2 = fun ω =>
          if ω ∈ A then (if ω ∈ D then 3 else 2) else (if ω ∈ B then 0 else 1) := ⟨_, rfl⟩
      have hX1m : Measurable X1 := by
        rw [hX1]
        exact Measurable.ite hAm (Measurable.ite hDm measurable_const measurable_const)
          (Measurable.ite hBm measurable_const measurable_const)
      have hX2m : Measurable X2 := by
        rw [hX2]
        exact Measurable.ite hAm (Measurable.ite hDm measurable_const measurable_const)
          (Measurable.ite hBm measurable_const measurable_const)
      have hX1L : X1 ∈ L1 P := ⟨hX1m, Integrable.of_bound hX1m.aestronglyMeasurable 3
        (ae_of_all _ (fun ω => by rw [hX1]; dsimp only; split_ifs <;> norm_num))⟩
      have hX2L : X2 ∈ L1 P := ⟨hX2m, Integrable.of_bound hX2m.aestronglyMeasurable 3
        (ae_of_all _ (fun ω => by rw [hX2]; dsimp only; split_ifs <;> norm_num))⟩
      have v1A : ∀ ω, ω ∈ A → 2 ≤ X1 ω := by
        intro ω h; rw [hX1]; dsimp only; rw [if_pos h]; split_ifs <;> norm_num
      have v1Ac : ∀ ω, ω ∉ A → X1 ω ≤ 1 := by
        intro ω h; rw [hX1]; dsimp only; rw [if_neg h]; split_ifs <;> norm_num
      have v1B : ∀ ω, ω ∈ B → X1 ω = 1 := by
        intro ω h; rw [hX1]; dsimp only; rw [if_neg (hBA h), if_pos h]
      have v1D : ∀ ω, ω ∈ D → X1 ω = 2 := by
        intro ω h; rw [hX1]; dsimp only; rw [if_pos (hDA h), if_pos h]
      have v2A : ∀ ω, ω ∈ A → 2 ≤ X2 ω := by
        intro ω h; rw [hX2]; dsimp only; rw [if_pos h]; split_ifs <;> norm_num
      have v2Ac : ∀ ω, ω ∉ A → X2 ω ≤ 1 := by
        intro ω h; rw [hX2]; dsimp only; rw [if_neg h]; split_ifs <;> norm_num
      have v2C : ∀ ω, ω ∉ A → ω ∉ B → X2 ω = 1 := by
        intro ω h h'; rw [hX2]; dsimp only; rw [if_neg h, if_neg h']
      have v2E : ∀ ω, ω ∈ A → ω ∉ D → X2 ω = 2 := by
        intro ω h h'; rw [hX2]; dsimp only; rw [if_pos h, if_neg h']
      have vSA : ∀ ω, ω ∈ A → X1 ω + X2 ω = 5 := by
        intro ω h; rw [hX1, hX2]; dsimp only; rw [if_pos h, if_pos h]; split_ifs <;> norm_num
      have vSAc : ∀ ω, ω ∉ A → X1 ω + X2 ω = 1 := by
        intro ω h; rw [hX1, hX2]; dsimp only; rw [if_neg h, if_neg h]; split_ifs <;> norm_num
      have hSm : Measurable (fun ω => X1 ω + X2 ω) := hX1m.add hX2m
      have G1 : ∀ X : Ω → ℝ, Measurable X → ∀ c, p ≤ P.real {ω | X ω ≤ c} → VaR P p X ≤ c :=
        fun X hX c h => by rw [hVaR]; exact csInf_le (hbdd X hX) h
      have G2 : ∀ X : Ω → ℝ, Measurable X → ∀ c, (∀ x < c, P.real {ω | X ω ≤ x} < p) →
          c ≤ VaR P p X := by
        intro X hX c h
        rw [hVaR]
        obtain ⟨x0, hx0⟩ := hne X hX
        apply le_csInf (⟨x0, (le_of_lt hx0 : p ≤ distFn P X x0)⟩ : Set.Nonempty {x | p ≤ distFn P X x})
        intro x hx
        by_contra hlt; push_neg at hlt
        have := h x hlt
        have hx' : p ≤ P.real {ω | X ω ≤ x} := hx
        linarith
      have G3 : ∀ X : Ω → ℝ, Measurable X → ∀ c, p < P.real {ω | X ω ≤ c} → VaRR P (1 - p) X ≤ c :=
        fun X hX c h => by
          rw [hVaRR]
          exact csInf_le ((hbdd X hX).mono (show {x | p < distFn P X x} ⊆ {x | p ≤ distFn P X x}
            from fun x hx => Set.mem_setOf.2 (le_of_lt (Set.mem_setOf.1 hx)))) h
      have G4 : ∀ X : Ω → ℝ, Measurable X → ∀ c, (∀ x < c, P.real {ω | X ω ≤ x} ≤ p) →
          c ≤ VaRR P (1 - p) X := by
        intro X hX c h
        rw [hVaRR]
        obtain ⟨x0, hx0⟩ := hne X hX
        apply le_csInf ⟨x0, hx0⟩
        intro x hx
        by_contra hlt; push_neg at hlt
        have := h x hlt
        have hx' : p < P.real {ω | X ω ≤ x} := hx
        linarith
      have a1 : VaR P p X1 ≤ 1 := G1 X1 hX1m 1 (by
        rw [← hAc]; exact measureReal_mono (fun ω hω => v1Ac ω hω) (measure_ne_top P _))
      have b1 : 1 ≤ VaR P p X1 := G2 X1 hX1m 1 (fun x hx => by
        have : P.real {ω | X1 ω ≤ x} ≤ P.real (Aᶜ \ B) := by
          refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
          have hω' : X1 ω ≤ x := hω
          by_cases hωA : ω ∈ A
          · have := v1A ω hωA; linarith
          by_cases hωB : ω ∈ B
          · have := v1B ω hωB; linarith
          exact ⟨hωA, hωB⟩
        linarith)
      have c1 : VaRR P (1 - p) X1 ≤ 2 := G3 X1 hX1m 2 (by
        have : P.real (Aᶜ ∪ D) ≤ P.real {ω | X1 ω ≤ 2} := by
          refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
          rcases hω with hω | hω
          · show X1 ω ≤ 2; have := v1Ac ω hω; linarith
          · show X1 ω ≤ 2; rw [v1D ω hω]
        linarith)
      have d1 : 2 ≤ VaRR P (1 - p) X1 := G4 X1 hX1m 2 (fun x hx => by
        rw [← hAc]
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
        have hω' : X1 ω ≤ x := hω
        intro hωA; have := v1A ω hωA; linarith)
      have a2 : VaR P p X2 ≤ 1 := G1 X2 hX2m 1 (by
        rw [← hAc]; exact measureReal_mono (fun ω hω => v2Ac ω hω) (measure_ne_top P _))
      have b2 : 1 ≤ VaR P p X2 := G2 X2 hX2m 1 (fun x hx => by
        have : P.real {ω | X2 ω ≤ x} ≤ P.real B := by
          refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
          have hω' : X2 ω ≤ x := hω
          by_cases hωA : ω ∈ A
          · have := v2A ω hωA; linarith
          by_contra hωB
          have := v2C ω hωA hωB; linarith
        linarith)
      have c2 : VaRR P (1 - p) X2 ≤ 2 := G3 X2 hX2m 2 (by
        have : P.real (Aᶜ ∪ (A \ D)) ≤ P.real {ω | X2 ω ≤ 2} := by
          refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
          rcases hω with hω | hω
          · show X2 ω ≤ 2; have := v2Ac ω hω; linarith
          · show X2 ω ≤ 2; rw [v2E ω hω.1 hω.2]
        linarith)
      have d2 : 2 ≤ VaRR P (1 - p) X2 := G4 X2 hX2m 2 (fun x hx => by
        rw [← hAc]
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
        have hω' : X2 ω ≤ x := hω
        intro hωA; have := v2A ω hωA; linarith)
      have aS : VaR P p (fun ω => X1 ω + X2 ω) ≤ 1 := G1 _ hSm 1 (by
        rw [← hAc]
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
        show X1 ω + X2 ω ≤ 1; rw [vSAc ω hω])
      have dS : 5 ≤ VaRR P (1 - p) (fun ω => X1 ω + X2 ω) := G4 _ hSm 5 (fun x hx => by
        rw [← hAc]
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top P _)
        have hω' : X1 ω + X2 ω ≤ x := hω
        intro hωA; have := vSA ω hωA; linarith)
      have htail : ∀ X : Ω → ℝ, (∀ ω ω', ω ∈ A → ω' ∉ A → X ω' ≤ X ω) → IsPTailEvent P p X A :=
        fun X h => ⟨⟨hAm, by rw [hAP]; linarith, by rw [hAP]; linarith,
          ae_of_all _ (fun z h1 h2 => h z.1 z.2 h1 h2)⟩, hAP⟩
      have hconc : IsPConcentrated P p ![X1, X2] := ⟨A, fun i => by
        fin_cases i
        · exact htail X1 (fun ω ω' h1 h2 => by have := v1A ω h1; have := v1Ac ω' h2; linarith)
        · exact htail X2 (fun ω ω' h1 h2 => by have := v2A ω h1; have := v2Ac ω' h2; linarith)⟩
      have hL : ∀ i, ![X1, X2] i ∈ L1 P := by
        intro i; fin_cases i
        · exact hX1L
        · exact hX2L
      have hsumS : (fun ω => ∑ i, ![X1, X2] i ω) = fun ω => X1 ω + X2 ω := by
        funext ω; simp [Fin.sum_univ_two]
      have hs1 : ∑ i, VaR P p (![X1, X2] i) = VaR P p X1 + VaR P p X2 := by
        simp [Fin.sum_univ_two]
      have hs2 : ∑ i, VaRR P (1 - p) (![X1, X2] i) = VaRR P (1 - p) X1 + VaRR P (1 - p) X2 := by
        simp [Fin.sum_univ_two]
      refine ⟨⟨2, ![X1, X2], hL, hconc, ?_⟩, ⟨2, ![X1, X2], hL, hconc, ?_⟩,
        ⟨2, ![X1, X2], hL, hconc, ?_⟩, ?_⟩
      · rw [hsumS, hs1]; linarith
      · rw [hs1, hs2]; linarith
      · rw [hsumS, hs2]; linarith
      · intro hadd
        have := hadd X1 hX1L X2 hX2L hconc
        have e : X1 + X2 = fun ω => X1 ω + X2 ω := rfl
        rw [e] at this
        linarith
