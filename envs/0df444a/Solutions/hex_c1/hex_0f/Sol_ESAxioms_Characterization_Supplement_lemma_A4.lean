-- Prove2me | solution 1 for ESAxioms.Characterization.Supplement.lemma_A4
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:06.523682+00:00
-- url     : https://prove2.me/submissions/acb2a723-3f88-464f-8064-e2d7f25a32df

import Mathlib
import Definitions.hex_a1.hex_03.Def_ESAxioms_Characterization_Setting

open MeasureTheory ProbabilityTheory

open ESAxioms
open ESAxioms.Characterization

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : TailRiskSharing.VaRConv.IsAtomless P) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (X : Ω → ℝ) (hX : Measurable X) (A : Set Ω) (hA : MeasurableSet A) :
    IsPTailEvent P p X A ↔
      ∃ U : Ω → ℝ, Measurable U ∧ P.map U = volume.restrict (Set.Icc (0 : ℝ) 1) ∧
        A =ᵐ[P] {ω | p < U ω} ∧ ∀ᵐ ω ∂P, VaR P (U ω) X = X ω := by
          -- distribution function facts
          have hF : ∀ x, TailRiskSharing.VaRConv.distFn P X x = cdf (P.map X) x := by
            intro x
            have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
            rw [cdf_eq_real, TailRiskSharing.VaRConv.distFn, measureReal_def, measureReal_def,
              Measure.map_apply hX measurableSet_Iic]
            rfl
          have hVaR : ∀ q, VaR P q X = sInf {x | q ≤ cdf (P.map X) x} := by
            intro q
            simp only [VaR, TailRiskSharing.VaRConv.VaRL, hF, sub_sub_cancel]
          have hne : ∀ q < 1, {x | q ≤ cdf (P.map X) x}.Nonempty := by
            intro q hq
            obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop (P.map X)).eventually (lt_mem_nhds hq)).exists
            exact ⟨x, hx.le⟩
          have hbdd : ∀ q > 0, BddBelow {x | q ≤ cdf (P.map X) x} := by
            intro q hq
            obtain ⟨b, hb⟩ := Filter.eventually_atBot.1
              ((tendsto_cdf_atBot (P.map X)).eventually (gt_mem_nhds hq))
            refine ⟨b, fun x hx => ?_⟩
            by_contra h
            push Not at h
            exact absurd (hb x h.le) (not_lt.2 hx)
          have hmono : ∀ q q', 0 < q' → q' ≤ q → q < 1 → VaR P q' X ≤ VaR P q X := by
            intro q q' hq' hqq hq1
            rw [hVaR, hVaR]
            apply csInf_le_csInf (hbdd q' hq') (hne q hq1)
            intro x hx
            exact le_trans hqq hx
          constructor
          · intro hT
            have hhalf : ∀ S, MeasurableSet S → 0 < P.real S → ∀ n : ℕ, ∃ T ⊆ S, MeasurableSet T ∧
                0 < P.real T ∧ P.real T ≤ P.real S / 2 ^ n := by
              intro S hS hpos n
              induction n with
              | zero => exact ⟨S, le_rfl, hS, hpos, by simp⟩
              | succ n ih =>
                obtain ⟨T, hTS, hT, hTpos, hTle⟩ := ih
                obtain ⟨t, htT, ht, htpos, htlt⟩ := hP T hT (by
                  rw [measureReal_def] at hTpos; exact ENNReal.toReal_pos_iff.1 hTpos |>.1)
                have htpos' : 0 < P.real t := by
                  rw [measureReal_def]; exact ENNReal.toReal_pos htpos.ne' (measure_ne_top _ _)
                have htlt' : P.real t < P.real T := by
                  rw [measureReal_def, measureReal_def]
                  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 htlt
                have hdiff : P.real (T \ t) = P.real T - P.real t := measureReal_diff htT ht
                rw [pow_succ, ← div_div]
                by_cases h : P.real t ≤ P.real T / 2
                · exact ⟨t, htT.trans hTS, ht, htpos', by
                    calc P.real t ≤ P.real T / 2 := h
                      _ ≤ P.real S / 2 ^ n / 2 := by linarith⟩
                · refine ⟨T \ t, Set.diff_subset.trans hTS, hT.diff ht, by linarith, ?_⟩
                  rw [hdiff]; push Not at h; linarith
            have hsmall : ∀ S, MeasurableSet S → 0 < P.real S → ∀ ε > 0, ∃ T ⊆ S, MeasurableSet T ∧
                0 < P.real T ∧ P.real T < ε := by
              intro S hS hpos ε hε
              obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
              obtain ⟨T, hTS, hT, hTpos, hTle⟩ := hhalf S hS hpos n
              refine ⟨T, hTS, hT, hTpos, ?_⟩
              have : P.real S ≤ 1 := measureReal_le_one
              calc P.real T ≤ P.real S / 2 ^ n := hTle
                _ ≤ 1 / 2 ^ n := by gcongr
                _ = (1/2)^n := by rw [one_div_pow]
                _ < ε := hn
            have hsier : ∀ S, MeasurableSet S → ∀ t, 0 ≤ t → t ≤ P.real S → ∃ T ⊆ S, MeasurableSet T ∧
                P.real T = t := by
              intro S hS t ht0 htS
              have hstep : ∀ T : Set Ω, ∃ R : Set Ω, (MeasurableSet T ∧ T ⊆ S ∧ P.real T ≤ t) →
                  (MeasurableSet R ∧ R ⊆ S \ T ∧ P.real T + P.real R ≤ t ∧
                    ∀ R', MeasurableSet R' → R' ⊆ S \ T → P.real T + P.real R' ≤ t →
                      P.real R' ≤ 2 * P.real R) := by
                intro T
                by_cases hT : MeasurableSet T ∧ T ⊆ S ∧ P.real T ≤ t
                · let C := {x : ℝ | ∃ R, MeasurableSet R ∧ R ⊆ S \ T ∧ P.real T + P.real R ≤ t ∧
                    x = P.real R}
                  have hC0 : (0:ℝ) ∈ C := ⟨∅, MeasurableSet.empty, Set.empty_subset _, by simp [hT.2.2],
                    by simp⟩
                  have hCb : BddAbove C := ⟨1, by rintro x ⟨R, -, -, -, rfl⟩; exact measureReal_le_one⟩
                  by_cases hc : sSup C = 0
                  · refine ⟨∅, fun _ => ⟨MeasurableSet.empty, Set.empty_subset _, by simp [hT.2.2], ?_⟩⟩
                    intro R' hR' hR'S hR't
                    have := le_csSup hCb ⟨R', hR', hR'S, hR't, rfl⟩
                    simp; linarith
                  · have hcpos : 0 < sSup C := lt_of_le_of_ne (le_csSup hCb hC0) (Ne.symm hc)
                    obtain ⟨x, ⟨R, hR, hRS, hRt, rfl⟩, hx⟩ := exists_lt_of_lt_csSup ⟨0, hC0⟩
                      (half_lt_self hcpos)
                    refine ⟨R, fun _ => ⟨hR, hRS, hRt, ?_⟩⟩
                    intro R' hR' hR'S hR't
                    have := le_csSup hCb ⟨R', hR', hR'S, hR't, rfl⟩
                    linarith
                · exact ⟨∅, fun h => absurd h hT⟩
              choose R hR using hstep
              let T : ℕ → Set Ω := fun n => Nat.rec ∅ (fun _ T => T ∪ R T) n
              have hTsucc : ∀ n, T (n+1) = T n ∪ R (T n) := fun n => rfl
              have hinv : ∀ n, MeasurableSet (T n) ∧ T n ⊆ S ∧ P.real (T n) ≤ t := by
                intro n
                induction n with
                | zero => exact ⟨MeasurableSet.empty, Set.empty_subset _, by simp [T, ht0]⟩
                | succ n ih =>
                  obtain ⟨h1, h2, h3, -⟩ := hR _ ih
                  rw [hTsucc]
                  refine ⟨ih.1.union h1, Set.union_subset ih.2.1 (h2.trans Set.diff_subset), ?_⟩
                  rw [measureReal_union (Set.disjoint_of_subset_right h2 Set.disjoint_sdiff_right) h1]
                  exact h3
              have hTmono : Monotone T := monotone_nat_of_le_succ (fun n => by
                rw [hTsucc]; exact Set.subset_union_left)
              let Ti := ⋃ n, T n
              have hTi : MeasurableSet Ti := MeasurableSet.iUnion (fun n => (hinv n).1)
              have hlim : Filter.Tendsto (fun n => P.real (T n)) Filter.atTop (nhds (P.real Ti)) := by
                have h := tendsto_measure_iUnion_atTop (μ := P) hTmono
                have := (ENNReal.tendsto_toReal (measure_ne_top P Ti)).comp h
                simp only [measureReal_def]; exact this
              have hTile : P.real Ti ≤ t := le_of_tendsto' hlim (fun n => (hinv n).2.2)
              refine ⟨Ti, Set.iUnion_subset (fun n => (hinv n).2.1), hTi, ?_⟩
              by_contra hne
              have hlt : P.real Ti < t := lt_of_le_of_ne hTile hne
              have hpos : 0 < P.real (S \ Ti) := by
                rw [measureReal_diff (Set.iUnion_subset (fun n => (hinv n).2.1)) hTi]; linarith
              obtain ⟨R', hR'S, hR', hR'pos, hR'lt⟩ := hsmall _ (hS.diff hTi) hpos (t - P.real Ti)
                (by linarith)
              have hgrow : ∀ n, P.real (T n) ≥ n * (P.real R' / 2) := by
                intro n
                induction n with
                | zero => simp
                | succ n ih =>
                  obtain ⟨h1, h2, h3, h4⟩ := hR _ (hinv n)
                  have hTnle : P.real (T n) ≤ P.real Ti :=
                    measureReal_mono (Set.subset_iUnion _ n)
                  have := h4 R' hR' (hR'S.trans (Set.diff_subset_diff_right (Set.subset_iUnion _ n)))
                    (by linarith)
                  rw [hTsucc, measureReal_union (Set.disjoint_of_subset_right h2 Set.disjoint_sdiff_right) h1]
                  push_cast; linarith
              obtain ⟨n, hn⟩ := exists_nat_gt (2 / P.real R')
              have := hgrow n
              have : (n:ℝ) * (P.real R' / 2) > 1 := by
                rw [div_lt_iff₀ hR'pos] at hn; linarith
              have : P.real (T n) ≤ 1 := measureReal_le_one
              linarith
            have hGal : ∀ q ∈ Set.Ioo (0:ℝ) 1, ∀ x, VaR P q X ≤ x ↔ q ≤ P.real {ω | X ω ≤ x} := by
              intro q hq x
              have hFx : P.real {ω | X ω ≤ x} = cdf (P.map X) x := hF x
              rw [hVaR, hFx]
              constructor
              · intro h
                have key : q ≤ cdf (P.map X) (sInf {x | q ≤ cdf (P.map X) x}) := by
                  have hrc := ((cdf (P.map X)).right_continuous (sInf {x | q ≤ cdf (P.map X) x})).mono
                    Set.Ioi_subset_Ici_self
                  apply ge_of_tendsto hrc
                  filter_upwards [self_mem_nhdsWithin] with y hy
                  obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt (hne q hq.2) hy
                  exact le_trans hz ((cdf (P.map X)).mono hzy.le)
                exact key.trans ((cdf (P.map X)).mono h)
              · intro h; exact csInf_le (hbdd q hq.1) h
            have hlt : ∀ q ∈ Set.Ioo (0:ℝ) 1, P.real {ω | X ω < VaR P q X} ≤ q := by
              intro q hq
              set v := VaR P q X with hv
              have hUn : {ω | X ω < v} = ⋃ n:ℕ, {ω | X ω ≤ v - 1/((n:ℝ)+1)} := by
                ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
                constructor
                · intro h; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h); exact ⟨n, by linarith⟩
                · rintro ⟨n, hn⟩; have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
                  linarith
              have hmon : Monotone (fun n:ℕ => {ω | X ω ≤ v - 1/((n:ℝ)+1)}) := by
                intro m n hmn ω hω
                simp only [Set.mem_setOf_eq] at *
                have : 1/((n:ℝ)+1) ≤ 1/((m:ℝ)+1) := by
                  gcongr
                linarith
              have hlim := tendsto_measure_iUnion_atTop (μ := P) hmon
              rw [← hUn] at hlim
              have hlim' := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hlim
              apply le_of_tendsto' hlim'
              intro n
              have h1 := (hGal q hq (v - 1/((n:ℝ)+1))).not.1 (by
                have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
                linarith)
              simp only [Function.comp, ← measureReal_def]
              linarith [not_le.1 h1]
            have hFL : ∀ S, MeasurableSet S → ∃ C : ℝ → Set Ω, (∀ t, MeasurableSet (C t)) ∧
                (∀ t, C t ⊆ S) ∧ Monotone C ∧ ∀ t, 0 ≤ t → t ≤ P.real S → P.real (C t) = t := by
              intro S hS
              classical
              set s := P.real S with hs_def
              have hs0 : 0 ≤ s := measureReal_nonneg
              have hpick : ∀ R : Set Ω, ∀ t : ℝ, ∃ T, T ⊆ R ∧ MeasurableSet T ∧
                  (MeasurableSet R → 0 ≤ t → t ≤ P.real R → P.real T = t) := by
                intro R t
                by_cases h : MeasurableSet R ∧ 0 ≤ t ∧ t ≤ P.real R
                · obtain ⟨T, hTR, hT, hPT⟩ := hsier R h.1 t h.2.1 h.2.2
                  exact ⟨T, hTR, hT, fun _ _ _ => hPT⟩
                · exact ⟨∅, Set.empty_subset _, MeasurableSet.empty, fun a b c => absurd ⟨a, b, c⟩ h⟩
              choose T hTsub hTm hTP using hpick
              let step : (ℕ → Set Ω) → ℕ → (ℕ → Set Ω) := fun g n j =>
                if Even j then g (j/2) else g (j/2) ∪ T (g (j/2+1) \ g (j/2))
                  (min ((j:ℝ) / 2^(n+1)) 1 * s - P.real (g (j/2)))
              let g : ℕ → ℕ → Set Ω := fun n =>
                Nat.rec (fun k => if k = 0 then ∅ else S) (fun n g => step g n) n
              have hg0 : ∀ k, g 0 k = if k = 0 then ∅ else S := fun k => rfl
              have hgs : ∀ n j, g (n+1) j = step (g n) n j := fun n j => rfl
              have hE : ∀ n k, g (n+1) (2*k) = g n k := by
                intro n k
                rw [hgs]; simp only [step]
                rw [if_pos (even_two_mul k)]; congr 1; omega
              have hO : ∀ n k, g (n+1) (2*k+1) = g n k ∪ T (g n (k+1) \ g n k)
                  (min (((2*k+1 : ℕ):ℝ) / 2^(n+1)) 1 * s - P.real (g n k)) := by
                intro n k
                rw [hgs]; simp only [step]
                have h1 : ¬ Even (2*k+1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
                have h2 : (2*k+1)/2 = k := by omega
                rw [if_neg h1, h2]
              have hinv : ∀ n, (∀ k, MeasurableSet (g n k)) ∧ (∀ k, g n k ⊆ S) ∧ Monotone (g n) ∧
                  ∀ k, P.real (g n k) = min ((k:ℝ)/2^n) 1 * s := by
                intro n
                induction n with
                | zero =>
                  refine ⟨fun k => ?_, fun k => ?_, monotone_nat_of_le_succ (fun k => ?_), fun k => ?_⟩
                  · rw [hg0]; split_ifs; exacts [MeasurableSet.empty, hS]
                  · rw [hg0]; split_ifs; exacts [Set.empty_subset _, le_rfl]
                  · rw [hg0, hg0]; split_ifs <;> simp_all
                  · rw [hg0]; split_ifs with h
                    · simp [h]
                    · have : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
                      simp [min_eq_right this, hs_def]
                | succ n ih =>
                  obtain ⟨ihm, ihs, ihmono, ihP⟩ := ih
                  -- key measure facts for the odd step
                  have hle : ∀ k : ℕ, min ((k:ℝ)/2^n) 1 * s ≤ min (((2*k+1 : ℕ):ℝ) / 2^(n+1)) 1 * s ∧
                      min (((2*k+1 : ℕ):ℝ) / 2^(n+1)) 1 * s ≤ min (((k+1 : ℕ):ℝ)/2^n) 1 * s := by
                    intro k
                    have e1 : (k:ℝ)/2^n = (2*k:ℝ)/2^(n+1) := by rw [pow_succ]; field_simp
                    have e2 : (((k+1 : ℕ):ℝ))/2^n = (2*k+2:ℝ)/2^(n+1) := by
                      rw [pow_succ]; push_cast; field_simp
                    rw [e1, e2]; push_cast
                    constructor
                    · apply mul_le_mul_of_nonneg_right _ hs0
                      apply min_le_min_right
                      apply div_le_div_of_nonneg_right _ (by positivity); linarith
                    · apply mul_le_mul_of_nonneg_right _ hs0
                      apply min_le_min_right
                      apply div_le_div_of_nonneg_right _ (by positivity); linarith
                  have hOP : ∀ k, P.real (g (n+1) (2*k+1)) = min (((2*k+1 : ℕ):ℝ) / 2^(n+1)) 1 * s := by
                    intro k
                    rw [hO]
                    have hsub := hTsub (g n (k+1) \ g n k) (min (((2*k+1 : ℕ):ℝ) / 2^(n+1)) 1 * s -
                      P.real (g n k))
                    rw [measureReal_union (Set.disjoint_of_subset_right hsub Set.disjoint_sdiff_right)
                      (hTm _ _)]
                    rw [hTP _ _ ((ihm (k+1)).diff (ihm k)) (by rw [ihP]; linarith [(hle k).1])
                      (by rw [measureReal_diff (ihmono (Nat.le_succ k)) (ihm k), ihP, ihP]
                          linarith [(hle k).2])]
                    ring
                  refine ⟨fun j => ?_, fun j => ?_, monotone_nat_of_le_succ (fun j => ?_), fun j => ?_⟩
                  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
                    · rw [hE]; exact ihm k
                    · rw [hO]; exact (ihm k).union (hTm _ _)
                  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
                    · rw [hE]; exact ihs k
                    · rw [hO]
                      exact Set.union_subset (ihs k)
                        ((hTsub _ _).trans (Set.diff_subset.trans (ihs (k+1))))
                  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
                    · rw [hE, hO]; exact Set.subset_union_left
                    · have : 2*k+1+1 = 2*(k+1) := by ring
                      rw [this, hE, hO]
                      exact Set.union_subset (ihmono (Nat.le_succ k))
                        ((hTsub _ _).trans Set.diff_subset)
                  · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
                    · rw [hE, ihP]
                      congr 2
                      rw [pow_succ]; push_cast; field_simp
                    · exact hOP k
              -- the real-indexed family
              let D : ℝ → ℕ → Set Ω := fun t n => g n ⌊t * 2^n / s⌋₊
              refine ⟨fun t => ⋃ n, D t n, fun t => MeasurableSet.iUnion (fun n => (hinv n).1 _),
                fun t => Set.iUnion_subset (fun n => (hinv n).2.1 _), ?_, ?_⟩
              · intro t t' htt
                apply Set.iUnion_mono
                intro n
                apply (hinv n).2.2.1
                apply Nat.floor_mono
                apply div_le_div_of_nonneg_right _ hs0
                exact mul_le_mul_of_nonneg_right htt (by positivity)
              · intro t ht0 hts
                rcases hs0.lt_or_eq with hspos | hszero
                swap
                · have ht : t = 0 := by linarith
                  subst ht
                  apply le_antisymm _ measureReal_nonneg
                  calc P.real (⋃ n, D 0 n) ≤ P.real S :=
                        measureReal_mono (Set.iUnion_subset (fun n => (hinv n).2.1 _))
                    _ = 0 := hszero.symm
                have hDmono : Monotone (D t) := by
                  apply monotone_nat_of_le_succ
                  intro n
                  show g n _ ⊆ g (n+1) _
                  rw [← hE]
                  apply (hinv (n+1)).2.2.1
                  set x := t * 2^n / s
                  have hx : t * 2^(n+1) / s = 2 * x := by simp only [x]; rw [pow_succ]; ring
                  rw [hx]
                  have hx0 : 0 ≤ x := by positivity
                  apply Nat.le_floor
                  push_cast
                  linarith [Nat.floor_le hx0]
                have hbound : ∀ n, t - s / 2^n ≤ P.real (D t n) ∧ P.real (D t n) ≤ t := by
                  intro n
                  show t - s / 2^n ≤ P.real (g n _) ∧ P.real (g n _) ≤ t
                  rw [(hinv n).2.2.2]
                  set x := t * 2^n / s
                  have hx0 : 0 ≤ x := by positivity
                  have h1 := Nat.floor_le hx0
                  have h2 := Nat.lt_floor_add_one x
                  have h2n : (0:ℝ) < 2^n := by positivity
                  have hk : (⌊x⌋₊ : ℝ) / 2^n ≤ 1 := by
                    rw [div_le_one h2n]
                    calc (⌊x⌋₊ : ℝ) ≤ x := h1
                      _ ≤ 2^n := by
                        simp only [x]; rw [div_le_iff₀ hspos]
                        nlinarith
                  rw [min_eq_left hk]
                  have hxs : x * s = t * 2^n := by simp only [x]; field_simp
                  constructor
                  · rw [div_mul_eq_mul_div, le_div_iff₀ h2n]
                    have : (x - 1) * s ≤ (⌊x⌋₊:ℝ) * s := mul_le_mul_of_nonneg_right (by linarith) hs0
                    have e : (t - s / 2^n) * 2^n = t*2^n - s := by field_simp
                    rw [e]; linarith
                  · rw [div_mul_eq_mul_div, div_le_iff₀ h2n]
                    have : (⌊x⌋₊:ℝ) * s ≤ x * s := mul_le_mul_of_nonneg_right h1 hs0
                    linarith
                have hlim : Filter.Tendsto (fun n => P.real (D t n)) Filter.atTop
                    (nhds (P.real (⋃ n, D t n))) := by
                  have h := tendsto_measure_iUnion_atTop (μ := P) hDmono
                  have := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp h
                  simp only [measureReal_def]; exact this
                have hup : P.real (⋃ n, D t n) ≤ t := le_of_tendsto' hlim (fun n => (hbound n).2)
                apply le_antisymm hup
                by_contra hlt
                push Not at hlt
                obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (t - P.real (⋃ n, D t n)) / s by
                  apply div_pos _ hspos; linarith) (by norm_num : (1/2:ℝ) < 1)
                have h1 := (hbound n).1
                have h2 : P.real (D t n) ≤ P.real (⋃ n, D t n) := measureReal_mono (Set.subset_iUnion _ n)
                have h3 : s / 2^n = s * (1/2)^n := by rw [one_div_pow]; ring
                rw [lt_div_iff₀ hspos] at hn
                nlinarith
            have hI2 : P (A ∩ {ω | X ω < VaR P p X}) = 0 ∧ P (Aᶜ ∩ {ω | VaR P p X < X ω}) = 0 := by
              obtain ⟨⟨-, -, -, hprod⟩, hPA⟩ := hT
              have hAc : P.real Aᶜ = p := by rw [probReal_compl_eq_one_sub hA, hPA]; ring
              have hK : ∀ r : ℝ, P (A ∩ {ω | X ω ≤ r}) = 0 ∨ P (Aᶜ ∩ {ω | r < X ω}) = 0 := by
                intro r
                rw [← mul_eq_zero, ← Measure.prod_prod]
                rw [ae_iff] at hprod
                refine measure_mono_null ?_ hprod
                rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, hb1, hb2⟩
                simp only [Set.mem_setOf_eq] at *
                intro h
                have := h ha1 hb1
                linarith
              have hposR : ∀ s : Set Ω, P s ≠ 0 → 0 < P.real s := fun s hs =>
                ENNReal.toReal_pos hs (measure_ne_top _ _)
              have hR0 : ∀ s : Set Ω, P s = 0 → P.real s = 0 := fun s hs => by
                simp [measureReal_def, hs]
              have hmX : ∀ r : ℝ, MeasurableSet {ω | X ω ≤ r} := fun r => hX measurableSet_Iic
              have hmX' : ∀ r : ℝ, MeasurableSet {ω | r < X ω} := fun r => hX measurableSet_Ioi
              constructor
              · have hsub : A ∩ {ω | X ω < VaR P p X} ⊆
                    ⋃ q : ℚ, {ω | ω ∈ A ∧ X ω ≤ q ∧ (q:ℝ) < VaR P p X} := by
                  rintro ω ⟨h1, h2⟩
                  simp only [Set.mem_setOf_eq] at h2
                  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
                  exact Set.mem_iUnion.2 ⟨q, h1, hq1.le, hq2⟩
                refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
                by_cases hqv : (q:ℝ) < VaR P p X
                · have hlt : P.real {ω | X ω ≤ q} < p := by
                    by_contra h; push_neg at h
                    exact absurd ((hGal p hp q).2 h) (not_le.2 hqv)
                  have hcov : P.real Aᶜ ≤ P.real (Aᶜ ∩ {ω | (q:ℝ) < X ω}) + P.real {ω | X ω ≤ q} := by
                    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
                    intro ω hω
                    by_cases h : (q:ℝ) < X ω
                    · exact Or.inl ⟨hω, h⟩
                    · exact Or.inr (not_lt.1 h)
                  rcases hK q with h | h
                  · refine measure_mono_null ?_ h
                    intro ω hω; exact ⟨hω.1, hω.2.1⟩
                  · have := hR0 _ h; linarith
                · exact measure_mono_null (fun ω hω => absurd hω.2.2 hqv) measure_empty
              · have hsub : Aᶜ ∩ {ω | VaR P p X < X ω} ⊆
                    ⋃ q : ℚ, {ω | ω ∈ Aᶜ ∧ (q:ℝ) < X ω ∧ VaR P p X < q} := by
                  rintro ω ⟨h1, h2⟩
                  simp only [Set.mem_setOf_eq] at h2
                  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
                  exact Set.mem_iUnion.2 ⟨q, h1, hq2, hq1⟩
                refine measure_mono_null hsub (measure_iUnion_null fun q => ?_)
                by_cases hqv : VaR P p X < q
                · have hge : p ≤ P.real {ω | X ω ≤ q} := (hGal p hp q).1 hqv.le
                  refine measure_mono_null (t := Aᶜ ∩ {ω | (q:ℝ) < X ω}) (fun ω hω => ⟨hω.1, hω.2.1⟩) ?_
                  by_contra hne
                  have hpos := hposR _ hne
                  rcases hK q with h | h
                  · have h0 := hR0 _ h
                    have hcov : P.real {ω | X ω ≤ q} ≤ P.real (A ∩ {ω | X ω ≤ q}) +
                        P.real (Aᶜ ∩ {ω | X ω ≤ q}) := by
                      refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
                      intro ω hω
                      by_cases h : ω ∈ A
                      · exact Or.inl ⟨h, hω⟩
                      · exact Or.inr ⟨h, hω⟩
                    have hsplit : P.real (Aᶜ ∩ {ω | X ω ≤ q}) + P.real (Aᶜ ∩ {ω | (q:ℝ) < X ω}) =
                        P.real Aᶜ := by
                      rw [← measureReal_union _ (hA.compl.inter (hmX' _))]
                      · congr 1; ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
                        constructor
                        · rintro (h | h) <;> exact h.1
                        · intro h; by_cases h' : (q:ℝ) < X ω
                          · exact Or.inr ⟨h, h'⟩
                          · exact Or.inl ⟨h, not_lt.1 h'⟩
                      · rw [Set.disjoint_left]; rintro ω ⟨-, h1⟩ ⟨-, h2⟩
                        simp only [Set.mem_setOf_eq] at h1 h2; linarith
                    linarith
                  · exact hne h
                · exact measure_mono_null (fun ω hω => absurd hω.2.2 hqv) measure_empty
            have hI3 : ∀ B : ℝ → Set Ω, (∀ q, MeasurableSet (B q)) →
                (∀ q q', 0 < q → q ≤ q' → q' < 1 → B q ⊆ B q') →
                (∀ q ∈ Set.Ioo (0:ℝ) 1, P.real (B q) = q) →
                ∃ U : Ω → ℝ, Measurable U ∧ P.map U = volume.restrict (Set.Icc (0 : ℝ) 1) ∧
                  (∀ ω, ∀ q ∈ Set.Ioo (0:ℝ) 1, U ω < q → ω ∈ B q) ∧
                  (∀ ω, ∀ q ∈ Set.Ioo (0:ℝ) 1, q < U ω → ω ∉ B q) ∧
                  (∀ q ∈ Set.Ioo (0:ℝ) 1, B q =ᵐ[P] {ω | U ω ≤ q}) := by
              intro B hBm hBmono hBP
              classical
              let S : Ω → Set ℝ := fun ω => {x : ℝ | (∃ q : ℚ, (q:ℝ) = x) ∧ 0 < x ∧ x < 1 ∧ ω ∈ B x}
              let U : Ω → ℝ := fun ω => sInf (insert 1 (S ω))
              have hbdd : ∀ ω, BddBelow (insert 1 (S ω)) := fun ω => ⟨0, by
                rintro x (rfl | ⟨-, hx, -⟩) <;> [norm_num; exact hx.le]⟩
              have hU1 : ∀ ω, U ω ≤ 1 := fun ω => csInf_le (hbdd ω) (Set.mem_insert _ _)
              have hU0 : ∀ ω, 0 ≤ U ω := fun ω => le_csInf ⟨1, Set.mem_insert _ _⟩ (by
                rintro x (rfl | ⟨-, hx, -⟩) <;> [norm_num; exact hx.le])
              have ha : ∀ ω, ∀ q ∈ Set.Ioo (0:ℝ) 1, U ω < q → ω ∈ B q := by
                intro ω q hq h
                obtain ⟨x, hx, hxq⟩ := exists_lt_of_csInf_lt ⟨1, Set.mem_insert _ _⟩ h
                rcases hx with rfl | ⟨-, hx0, hx1, hxB⟩
                · exact absurd hq.2 (not_lt.2 hxq.le)
                · exact hBmono x q hx0 hxq.le hq.2 hxB
              have hb : ∀ ω, ∀ q ∈ Set.Ioo (0:ℝ) 1, q < U ω → ω ∉ B q := by
                intro ω q hq h hB
                obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h
                have hr1' : (r:ℝ) < 1 := lt_of_lt_of_le hr2 (hU1 ω)
                have : U ω ≤ r := csInf_le (hbdd ω) (Set.mem_insert_of_mem _
                  ⟨⟨r, rfl⟩, hq.1.trans hr1, hr1', hBmono q r hq.1 hr1.le hr1' hB⟩)
                linarith
              have hset : ∀ u, 0 ≤ u → u < 1 → U ⁻¹' Set.Iic u = ⋂ (q : ℚ) (_ : u < (q:ℝ) ∧ (q:ℝ) < 1), B q := by
                intro u hu0 hu1
                ext ω
                simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
                constructor
                · intro h q hq
                  exact ha ω q ⟨lt_of_le_of_lt hu0 hq.1, hq.2⟩ (lt_of_le_of_lt h hq.1)
                · intro h
                  by_contra hne
                  push Not at hne
                  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hne
                  have hr1' : (r:ℝ) < 1 := lt_of_lt_of_le hr2 (hU1 ω)
                  have : U ω ≤ r := csInf_le (hbdd ω) (Set.mem_insert_of_mem _
                    ⟨⟨r, rfl⟩, lt_of_le_of_lt hu0 hr1, hr1', h r ⟨hr1, hr1'⟩⟩)
                  linarith
              have hmeasS : ∀ u, MeasurableSet (U ⁻¹' Set.Iic u) := by
                intro u
                rcases lt_or_ge u 0 with hu | hu
                · have : U ⁻¹' Set.Iic u = ∅ := by
                    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
                      not_le]; linarith [hU0 ω]
                  rw [this]; exact MeasurableSet.empty
                rcases lt_or_ge u 1 with hu1 | hu1
                · rw [hset u hu hu1]
                  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => hBm q
                · have : U ⁻¹' Set.Iic u = Set.univ := by
                    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
                    linarith [hU1 ω]
                  rw [this]; exact MeasurableSet.univ
              have hUm : Measurable U := measurable_of_Iic hmeasS
              have hsub : ∀ u, ∀ q ∈ Set.Ioo (0:ℝ) 1, u < q → U ⁻¹' Set.Iic u ⊆ B q := by
                intro u q hq huq ω hω
                exact ha ω q hq (lt_of_le_of_lt hω huq)
              have hsub2 : ∀ q ∈ Set.Ioo (0:ℝ) 1, B q ⊆ U ⁻¹' Set.Iic q := by
                intro q hq ω hω
                by_contra h
                exact hb ω q hq (lt_of_not_ge h) hω
              have hle : ∀ u, 0 ≤ u → u < 1 → P.real (U ⁻¹' Set.Iic u) ≤ u := by
                intro u hu0 hu1
                apply le_of_forall_gt_imp_ge_of_dense
                intro q hq
                rcases lt_or_ge q 1 with hq1 | hq1
                · calc P.real (U ⁻¹' Set.Iic u) ≤ P.real (B q) := measureReal_mono (hsub u q ⟨by linarith, hq1⟩ hq)
                    _ = q := hBP q ⟨by linarith, hq1⟩
                · exact le_trans measureReal_le_one hq1
              have hge : ∀ u ∈ Set.Ioo (0:ℝ) 1, u ≤ P.real (U ⁻¹' Set.Iic u) := by
                intro u hu
                calc u = P.real (B u) := (hBP u hu).symm
                  _ ≤ _ := measureReal_mono (hsub2 u hu)
              have hval : ∀ u, 0 ≤ u → u ≤ 1 → P.real (U ⁻¹' Set.Iic u) = u := by
                intro u hu0 hu1
                rcases eq_or_lt_of_le hu1 with rfl | hu1'
                · have : U ⁻¹' Set.Iic 1 = Set.univ := by
                    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]; exact hU1 ω
                  rw [this]; simp
                rcases eq_or_lt_of_le hu0 with rfl | hu0'
                · exact le_antisymm (hle 0 le_rfl hu1') measureReal_nonneg
                · exact le_antisymm (hle u hu0 hu1') (hge u ⟨hu0', hu1'⟩)
              refine ⟨U, hUm, ?_, ha, hb, ?_⟩
              · have : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hUm.aemeasurable
                apply Measure.ext_of_Iic
                intro a
                rw [Measure.map_apply hUm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
                rcases lt_or_ge a 0 with ha0 | ha0
                · have h1 : U ⁻¹' Set.Iic a = ∅ := by
                    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
                      not_le]; linarith [hU0 ω]
                  have h2 : Set.Iic a ∩ Set.Icc (0:ℝ) 1 = ∅ := by
                    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
                      iff_false, not_and]; intro h h'; linarith
                  rw [h1, h2]; simp
                rcases le_or_gt a 1 with ha1 | ha1
                · have h2 : Set.Iic a ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 a := by
                    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
                    constructor
                    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
                    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
                  have e := hval a ha0 ha1
                  rw [measureReal_def] at e
                  rw [h2, Real.volume_Icc, sub_zero]
                  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal e)
                · have h1 : U ⁻¹' Set.Iic a = Set.univ := by
                    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
                    linarith [hU1 ω]
                  have h2 : Set.Iic a ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 1 := by
                    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
                    constructor
                    · rintro ⟨h1, h2⟩; exact h2
                    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, h2⟩
                  rw [h1, h2, Real.volume_Icc]; simp
              · intro q hq
                apply ae_eq_of_subset_of_measure_ge (hsub2 q hq) _ (hBm q).nullMeasurableSet
                  (measure_ne_top _ _)
                rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
                  ← measureReal_def, hBP q hq, hval q hq.1.le hq.2.le]
            have hI4 : ∀ U : Ω → ℝ, Measurable U → P.map U = volume.restrict (Set.Icc (0 : ℝ) 1) →
                (∀ ω, ∀ q ∈ Set.Ioo (0:ℝ) 1, U ω < q → X ω ≤ VaR P q X) →
                (∀ ω, ∀ q ∈ Set.Ioo (0:ℝ) 1, q < U ω → VaR P q X ≤ X ω) →
                ∀ᵐ ω ∂P, VaR P (U ω) X = X ω := by
              intro U hU hlaw ha hb
              have hUae : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0:ℝ) 1 := by
                apply ae_of_ae_map hU.aemeasurable (p := fun x => x ∈ Set.Ioo (0:ℝ) 1)
                rw [hlaw]
                rw [ae_restrict_iff' measurableSet_Icc]
                have := (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := (0:ℝ)) (b := 1))
                filter_upwards [this.mem_iff] with x hx h
                exact hx.2 h
              let g : ℝ → ℝ := fun q => if q ∈ Set.Ioo (0:ℝ) 1 then Real.arctan (VaR P q X)
                else if q ≤ 0 then -(Real.pi / 2) else Real.pi / 2
              have hg : Monotone g := by
                intro q q' hqq
                have l1 := Real.neg_pi_div_two_lt_arctan (VaR P q X)
                have l2 := Real.arctan_lt_pi_div_two (VaR P q X)
                have l3 := Real.neg_pi_div_two_lt_arctan (VaR P q' X)
                have l4 := Real.arctan_lt_pi_div_two (VaR P q' X)
                have pp := Real.pi_pos
                simp only [g, Set.mem_Ioo]
                split_ifs with h1 h2 h3 h2 h3 h4 h4 <;> (try push Not at *) <;> first
                  | exact Real.arctan_strictMono.monotone (hmono q' q h1.1 hqq h2.2)
                  | linarith
                  | (have := h1 h2; linarith [h4.2])
              have hJ := hg.countable_not_continuousAt
              have hJ0 : ∀ᵐ ω ∂P, U ω ∉ {x | ¬ContinuousAt g x} := by
                rw [ae_iff]
                simp only [not_not]
                have : {a | U a ∈ {x | ¬ContinuousAt g x}} = U ⁻¹' {x | ¬ContinuousAt g x} := rfl
                rw [this, ← Measure.map_apply hU hJ.measurableSet, hlaw]
                exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (hJ.measure_zero _).le)
              filter_upwards [hUae, hJ0] with ω hu hc
              simp only [not_not] at hc
              set u := U ω with hu_def
              apply le_antisymm
              · -- lower bound via Galois
                rw [hGal u hu]
                apply le_of_forall_lt_imp_le_of_dense
                intro q hq
                by_cases hq0 : q ≤ 0
                · exact hq0.trans measureReal_nonneg
                · push Not at hq0
                  have hq01 : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hq0, hq.trans hu.2⟩
                  exact (hGal q hq01 _).1 (hb ω q hq01 hq)

              · -- upper bound via right-continuity
                have ht : Filter.Tendsto g (nhdsWithin u (Set.Ioi u)) (nhds (g u)) :=
                  hc.tendsto.mono_left nhdsWithin_le_nhds
                have hev : ∀ᶠ q in nhdsWithin u (Set.Ioi u), Real.arctan (X ω) ≤ g q := by
                  have : Set.Ioo u 1 ∈ nhdsWithin u (Set.Ioi u) := Ioo_mem_nhdsGT hu.2
                  filter_upwards [this] with q hq
                  have hq01 : q ∈ Set.Ioo (0:ℝ) 1 := ⟨hu.1.trans hq.1, hq.2⟩
                  simp only [g, if_pos hq01]
                  exact Real.arctan_strictMono.monotone (ha ω q hq01 hq.1)
                have := ge_of_tendsto ht hev
                simp only [g, if_pos hu] at this
                exact Real.arctan_strictMono.le_iff_le.1 this
            -- pivoted families
            have hpiv : ∀ S M, MeasurableSet S → MeasurableSet M → M ⊆ S → ∃ C : ℝ → Set Ω,
                (∀ t, MeasurableSet (C t)) ∧ (∀ t, C t ⊆ S) ∧ Monotone C ∧
                (∀ t, 0 ≤ t → t ≤ P.real S → P.real (C t) = t) ∧ C (P.real M) = M := by
              intro S M hS hM hMS
              obtain ⟨C1, h1m, h1s, h1mono, h1P⟩ := hFL M hM
              obtain ⟨C2, h2m, h2s, h2mono, h2P⟩ := hFL (S \ M) (hS.diff hM)
              set m := P.real M with hm
              have hSM : P.real (S \ M) = P.real S - m := measureReal_diff hMS hM
              refine ⟨fun t => if t < m then C1 t else if t ≤ m then M else M ∪ C2 (t - m),
                ?_, ?_, ?_, ?_, ?_⟩
              · intro t; dsimp only; split_ifs
                · exact h1m t
                · exact hM
                · exact hM.union (h2m _)
              · intro t; dsimp only; split_ifs
                · exact (h1s t).trans hMS
                · exact hMS
                · exact Set.union_subset hMS ((h2s _).trans Set.diff_subset)
              · intro t t' htt'
                dsimp only
                split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
                  | exact h1mono htt'
                  | exact h1s t
                  | exact (h1s t).trans Set.subset_union_left
                  | exact le_rfl
                  | exact Set.subset_union_left
                  | exact Set.union_subset_union_right _ (h2mono (by linarith))
                  | (exfalso; linarith)
              · intro t ht0 htS
                dsimp only
                split_ifs with h1 h2
                · exact h1P t ht0 h1.le
                · linarith [not_lt.1 h1]
                · rw [measureReal_union (Set.disjoint_of_subset_right (h2s _) Set.disjoint_sdiff_right)
                    (h2m _), h2P _ (by linarith) (by linarith)]
                  ring
              · dsimp only; simp
            choose Cf hCfm hCfs hCfmono hCfP hCfM using hpiv
            have hEq : ∀ x : ℝ, MeasurableSet {ω | X ω = x} := fun x => measurableSet_eq_fun hX measurable_const
            let Cx : ℝ → ℝ → Set Ω := fun x => Cf {ω | X ω = x} (Aᶜ ∩ {ω | X ω = x}) (hEq x)
              (hA.compl.inter (hEq x)) Set.inter_subset_right
            let B : ℝ → Set Ω := fun q =>
              {ω | X ω < VaR P q X} ∪ Cx (VaR P q X) (q - P.real {ω | X ω < VaR P q X})
            have hBm : ∀ q, MeasurableSet (B q) := fun q =>
              (measurableSet_lt hX measurable_const).union (hCfm _ _ _ _ _ _)
            have hBsub : ∀ q, B q ⊆ {ω | X ω ≤ VaR P q X} := by
              intro q ω hω
              rcases hω with h | h
              · exact le_of_lt (show X ω < VaR P q X from h)
              · have := hCfs _ _ _ _ _ _ h
                exact le_of_eq this
            have hBsup : ∀ q, {ω | X ω < VaR P q X} ⊆ B q := fun q => Set.subset_union_left
            have hBmono : ∀ q q', 0 < q → q ≤ q' → q' < 1 → B q ⊆ B q' := by
              intro q q' hq hqq hq1
              have hvv := hmono q' q hq hqq hq1
              rcases lt_or_eq_of_le hvv with hlt' | heq
              · intro ω hω
                exact hBsup q' (lt_of_le_of_lt (hBsub q hω) hlt')
              · have hB : ∀ r, B r = {ω | X ω < VaR P r X} ∪
                    Cx (VaR P r X) (r - P.real {ω | X ω < VaR P r X}) := fun r => rfl
                rw [hB q, hB q', ← heq]
                exact Set.union_subset_union_right _ (hCfmono _ _ _ _ _ (by linarith))
            have hBP : ∀ q ∈ Set.Ioo (0:ℝ) 1, P.real (B q) = q := by
              intro q hq
              set v := VaR P q X
              have hdisj : Disjoint {ω | X ω < v} (Cx v (q - P.real {ω | X ω < v})) := by
                rw [Set.disjoint_left]
                intro ω h1 h2
                have := hCfs _ _ _ _ _ _ h2
                simp only [Set.mem_setOf_eq] at h1 this
                linarith
              have hc := hlt q hq
              have hle : q ≤ P.real {ω | X ω ≤ v} := (hGal q hq v).1 le_rfl
              have hsplit : P.real {ω | X ω ≤ v} = P.real {ω | X ω < v} + P.real {ω | X ω = v} := by
                rw [← measureReal_union _ (hEq v)]
                · congr 1; ext ω; simp only [Set.mem_setOf_eq, Set.mem_union]
                  constructor
                  · intro h; rcases lt_or_eq_of_le h with h | h
                    · exact Or.inl h
                    · exact Or.inr h
                  · rintro (h | h)
                    · exact h.le
                    · exact h.le
                · rw [Set.disjoint_left]; intro ω h1 h2
                  simp only [Set.mem_setOf_eq] at h1 h2; linarith
              show P.real ({ω | X ω < v} ∪ Cx v (q - P.real {ω | X ω < v})) = q
              rw [measureReal_union hdisj (hCfm _ _ _ _ _ _), hCfP _ _ _ _ _ _ (by linarith)
                (by linarith)]
              ring
                -- B p =ᵐ Aᶜ
            set v := VaR P p X with hvdef
            set c := P.real {ω | X ω < v} with hcdef
            have hB' : Filter.EventuallyEq (ae P) ({ω | X ω < v} ∪ (Aᶜ ∩ {ω | X ω = v}) : Set Ω)
                (Aᶜ : Set Ω) := by
              refine ae_eq_set.2 ⟨?_, ?_⟩
              · apply measure_mono_null _ hI2.1
                intro ω hω
                rcases hω with ⟨h1 | h1, h2⟩
                · exact ⟨not_not.1 h2, h1⟩
                · exact absurd h1.1 h2
              · apply measure_mono_null _ hI2.2
                intro ω hω
                refine ⟨hω.1, ?_⟩
                have hn1 : ¬ X ω < v := fun h => hω.2 (Or.inl h)
                have hn2 : ¬ X ω = v := fun h => hω.2 (Or.inr ⟨hω.1, h⟩)
                show v < X ω
                rcases lt_trichotomy (X ω) v with h | h | h
                · exact absurd h hn1
                · exact absurd h hn2
                · exact h
            have hPAc : P.real Aᶜ = p := by
              norm_num [measureReal_compl hA, hT.2]
            have hPM : P.real (Aᶜ ∩ {ω | X ω = v}) = p - c := by
              have h1 : P.real ({ω | X ω < v} ∪ (Aᶜ ∩ {ω | X ω = v})) = p := by
                rw [← hPAc]; exact measureReal_congr hB'
              rw [measureReal_union _ (hA.compl.inter (hEq v))] at h1
              · linarith
              · rw [Set.disjoint_left]; intro ω h1 h2
                simp only [Set.mem_setOf_eq, Set.mem_inter_iff] at h1 h2; linarith [h2.2]
            have hBp : B p = {ω | X ω < v} ∪ (Aᶜ ∩ {ω | X ω = v}) := by
              show {ω | X ω < v} ∪ Cx v (p - c) = _
              congr 1
              rw [← hPM]
              exact hCfM _ _ _ _ _
            obtain ⟨U, hUm, hlaw, ha, hb, hae⟩ := hI3 B hBm hBmono hBP
            refine ⟨U, hUm, hlaw, ?_, ?_⟩
            · have hBpae : Filter.EventuallyEq (ae P) (B p) (Aᶜ : Set Ω) := by rw [hBp]; exact hB'
              have h1 : Filter.EventuallyEq (ae P) (Aᶜ : Set Ω) {ω | U ω ≤ p} :=
                hBpae.symm.trans (hae p hp)
              have h2 : Filter.EventuallyEq (ae P) (Aᶜᶜ : Set Ω) ({ω | U ω ≤ p}ᶜ : Set Ω) := h1.compl
              have : ({ω | U ω ≤ p}ᶜ : Set Ω) = {ω | p < U ω} := by ext ω; simp
              rw [compl_compl, this] at h2
              exact h2
            · apply hI4 U hUm hlaw
              · intro ω q hq hUq
                exact hBsub q (ha ω q hq hUq)
              · intro ω q hq hqU
                have := hb ω q hq hqU
                by_contra hcon
                exact this (hBsup q (lt_of_not_ge hcon))
          · rintro ⟨U, hU, hlaw, hAU, hq⟩
            have hUae : ∀ᵐ ω ∂P, U ω ∈ Set.Ioo (0:ℝ) 1 := by
              apply ae_of_ae_map hU.aemeasurable (p := fun x => x ∈ Set.Ioo (0:ℝ) 1)
              rw [hlaw]
              rw [ae_restrict_iff' measurableSet_Icc]
              have := (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := (0:ℝ)) (b := 1))
              filter_upwards [this.mem_iff] with x hx h
              exact hx.2 h
            have hPA : P.real A = 1 - p := by
              rw [measureReal_def, measure_congr hAU]
              have : {ω | p < U ω} = U ⁻¹' Set.Ioi p := rfl
              have e : Set.Ioi p ∩ Set.Icc (0:ℝ) 1 = Set.Ioc p 1 := by
                ext x
                simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
                constructor
                · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
                · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith [hp.1], h3⟩
              rw [this, ← Measure.map_apply hU measurableSet_Ioi, hlaw,
                Measure.restrict_apply measurableSet_Ioi, e, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith [hp.2])]
            refine ⟨⟨hA, by rw [hPA]; linarith [hp.2], by rw [hPA]; linarith [hp.1], ?_⟩, hPA⟩
            have hG : ∀ᵐ ω ∂P, (ω ∈ A ↔ p < U ω) ∧ VaR P (U ω) X = X ω ∧ U ω ∈ Set.Ioo (0:ℝ) 1 := by
              filter_upwards [hAU.mem_iff, hq, hUae] with ω h1 h2 h3
              exact ⟨by simpa using h1, h2, h3⟩
            have h1 := Measure.quasiMeasurePreserving_fst (μ := P) (ν := P) |>.ae hG
            have h2 := Measure.quasiMeasurePreserving_snd (μ := P) (ν := P) |>.ae hG
            filter_upwards [h1, h2] with z hz1 hz2 hA1 hA2
            have u1 : p < U z.1 := hz1.1.1 hA1
            have u2 : U z.2 ≤ p := not_lt.1 (fun h => hA2 (hz2.1.2 h))
            rw [← hz1.2.1, ← hz2.2.1]
            exact hmono _ _ hz2.2.2.1 (by linarith) hz1.2.2.2
