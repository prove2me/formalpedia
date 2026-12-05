-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.capped_regulators_coordinate_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:31:59.711652+00:00
-- url     : https://prove2.me/submissions/4f96bed3-7865-4b08-86e5-d6caf18c59da

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Function MeasureTheory
open Kyprianou.Ch08.StorageV2.DeterministicConstruction

/-! Adapted from the measurable iteration in the accepted Avram
positive-barrier proof (Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d). -/

section ProofAux
namespace Kyprianou.Ch08.StorageV2.DeterministicConstruction

private theorem rsup_le {h : ℝ → ℝ} {t c : ℝ} (H : ∀ s ≤ t, h s ≤ c) : rsup h t ≤ c := by
  haveI : Nonempty (Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
  exact ciSup_le fun s => H s s.2

private theorem le_rsup {h : ℝ → ℝ} {t c s : ℝ} (hb : ∀ u ≤ t, h u ≤ c) (hs : s ≤ t) : h s ≤ rsup h t :=
  le_ciSup (f := fun u : Iic t => h u) ⟨c, by rintro _ ⟨u, rfl⟩; exact hb u u.2⟩ ⟨s, hs⟩

private theorem rsup_mono_t {h : ℝ → ℝ} {t t' c : ℝ} (hb : ∀ u ≤ t', h u ≤ c) (htt : t ≤ t') :
    rsup h t ≤ rsup h t' :=
  rsup_le fun s hs => le_rsup hb (hs.trans htt)

private theorem iter_snd (y : ℝ → ℝ) (a : ℝ) (n : ℕ) : (iter y a n).2 = updR y (iter y a n).1 := by
  cases n <;> rfl

private theorem iter_fst_succ (y : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    (iter y a (n + 1)).1 = updL y a (iter y a n).2 := rfl

private theorem band_bounds {y : ℝ → ℝ} {a : ℝ} (hy : PathHyp y a) (T : ℝ) :
    IterBounds y a T := (Kyprianou.Ch08.StorageV2.cadlag_capped_skorokhod_fixed_point y a hy).2 T

private theorem rsup_rc {h : ℝ → ℝ} (hrc : ∀ t, ContinuousWithinAt h (Ici t) t)
    (hb : ∀ t, ∃ c, ∀ u ≤ t, h u ≤ c) (t : ℝ) : ContinuousWithinAt (rsup h) (Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hrc t) (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hts : t ≤ s := hs
  obtain ⟨c, hc⟩ := hb s
  have h1 : rsup h t ≤ rsup h s := rsup_mono_t hc hts
  obtain ⟨c', hc'⟩ := hb t
  have ht : h t ≤ rsup h t := le_rsup hc' le_rfl
  have h2 : rsup h s ≤ rsup h t + ε / 2 := by
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · linarith [le_rsup hc' hut]
    · have := hδb (show u ∈ Ici t from hut.le)
        (by rw [Real.dist_eq] at hst ⊢; rw [abs_lt] at hst ⊢; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this; linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private theorem rsup_eq_countable {h : ℝ → ℝ} (hrc : ∀ t, ContinuousWithinAt h (Ici t) t)
    {t c : ℝ} (hc : ∀ u ≤ t, h u ≤ c) :
    rsup h t = max (h t) (⨆ q : {q : ℚ // (q : ℝ) < t}, h q) := by
  have hne : Nonempty {q : ℚ // (q : ℝ) < t} := by
    obtain ⟨q, hq⟩ := exists_rat_lt t; exact ⟨⟨q, hq⟩⟩
  have hbdd : BddAbove (range fun q : {q : ℚ // (q : ℝ) < t} => h q) :=
    ⟨c, by rintro _ ⟨q, rfl⟩; exact hc _ q.2.le⟩
  apply le_antisymm
  · refine rsup_le fun s hs => ?_
    rcases lt_or_eq_of_le hs with hlt | rfl
    · apply le_max_of_le_right
      by_contra hcon
      push Not at hcon
      set S := ⨆ q : {q : ℚ // (q : ℝ) < t}, h q
      obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hrc s) (h s - S) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < min t (s + δ) by
        exact lt_min hlt (by linarith))
      have hqt : (q : ℝ) < t := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hqs : (q : ℝ) < s + δ := lt_of_lt_of_le hq2 (min_le_right _ _)
      have := hδb (show (q : ℝ) ∈ Ici s from hq1.le)
        (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this
      have hle : h q ≤ S := le_ciSup hbdd (⟨q, hqt⟩ : {q : ℚ // (q : ℝ) < t})
      linarith
    · exact le_max_left _ _
  · exact max_le (le_rsup hc le_rfl) (ciSup_le fun q => le_rsup hc q.2.le)

private theorem rsup_measurable {Ω : Type*} {m : MeasurableSpace Ω} {H : Ω → ℝ → ℝ} {t : ℝ}
    (hrc : ∀ ω, ∀ s, ContinuousWithinAt (H ω) (Ici s) s)
    (hb : ∀ ω, ∃ c, ∀ u ≤ t, H ω u ≤ c)
    (hm : ∀ s ≤ t, Measurable[m] fun ω => H ω s) :
    Measurable[m] fun ω => rsup (H ω) t := by
  have : (fun ω => rsup (H ω) t) =
      fun ω => max (H ω t) (⨆ q : {q : ℚ // (q : ℝ) < t}, H ω q) := by
    funext ω; obtain ⟨c, hc⟩ := hb ω; exact rsup_eq_countable (hrc ω) hc
  rw [this]
  exact (hm t le_rfl).max (Measurable.iSup fun q => hm _ q.2.le)

section Iter

variable {y : ℝ → ℝ} {a : ℝ}

private theorem iter_rc (hy : PathHyp y a) (n : ℕ) : ∀ t,
    ContinuousWithinAt (iter y a n).1 (Ici t) t ∧ ContinuousWithinAt (iter y a n).2 (Ici t) t := by
  have hR : ∀ L : ℝ → ℝ, (∀ t, ContinuousWithinAt L (Ici t) t) →
      (∀ t, ∃ c, ∀ u ≤ t, max 0 (L u - y u) ≤ c) →
      ∀ t, ContinuousWithinAt (updR y L) (Ici t) t := fun L hL hb t =>
    rsup_rc (fun s => continuousWithinAt_const.max ((hL s).sub (hy.rc s))) hb t
  have hLu : ∀ R : ℝ → ℝ, (∀ t, ContinuousWithinAt R (Ici t) t) →
      (∀ t, ∃ c, ∀ u ≤ t, max 0 (y u + R u - a) ≤ c) →
      ∀ t, ContinuousWithinAt (updL y a R) (Ici t) t := fun R hR' hb t =>
    rsup_rc (fun s => continuousWithinAt_const.max (((hy.rc s).add (hR' s)).sub
      continuousWithinAt_const)) hb t
  have bR : ∀ m : ℕ, ∀ t, ∃ c, ∀ u ≤ t, max 0 ((iter y a m).1 u - y u) ≤ c := by
    intro m t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds hy t
    refine ⟨R' t, fun u hu => max_le (hR0 t) ?_⟩
    have h1 := (hb m u hu).1.2; have h2 := (hband u hu).2
    linarith [hR' hu]
  have bL : ∀ m : ℕ, ∀ t, ∃ c, ∀ u ≤ t, max 0 (y u + (iter y a m).2 u - a) ≤ c := by
    intro m t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds hy t
    refine ⟨L' t, fun u hu => max_le (hL0 t) ?_⟩
    have h1 := (hb m u hu).2.2; have h2 := (hband u hu).1
    linarith [hL' hu]
  induction n with
  | zero =>
    have h0 : ∀ t, ContinuousWithinAt (iter y a 0).1 (Ici t) t := fun t => continuousWithinAt_const
    intro t
    refine ⟨h0 t, ?_⟩
    rw [iter_snd]; exact hR _ h0 (bR 0) t
  | succ n ih =>
    have h1 : ∀ t, ContinuousWithinAt (iter y a (n + 1)).1 (Ici t) t := by
      rw [iter_fst_succ]; exact hLu _ (fun t => (ih t).2) (bL n)
    intro t
    refine ⟨h1 t, ?_⟩
    rw [iter_snd]; exact hR _ h1 (bR (n + 1)) t

end Iter

section Meas

variable {Ω : Type*} {mm : ℝ → MeasurableSpace Ω} {Y : Ω → ℝ → ℝ} {a : ℝ}

private theorem iter_measurable (hmm : Monotone mm) (hy : ∀ ω, PathHyp (Y ω) a)
    (hY : ∀ s, Measurable[mm s] fun ω => Y ω s) (n : ℕ) : ∀ t,
    Measurable[mm t] (fun ω => (iter (Y ω) a n).1 t) ∧
      Measurable[mm t] (fun ω => (iter (Y ω) a n).2 t) := by
  have bR : ∀ m : ℕ, ∀ ω t, ∃ c, ∀ u ≤ t, max 0 ((iter (Y ω) a m).1 u - Y ω u) ≤ c := by
    intro m ω t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds (hy ω) t
    refine ⟨R' t, fun u hu => max_le (hR0 t) ?_⟩
    have h1 := (hb m u hu).1.2; have h2 := (hband u hu).2
    linarith [hR' hu]
  have bL : ∀ m : ℕ, ∀ ω t, ∃ c, ∀ u ≤ t, max 0 (Y ω u + (iter (Y ω) a m).2 u - a) ≤ c := by
    intro m ω t
    obtain ⟨L', R', hL', hR', hb, hband, hL0, hR0⟩ := band_bounds (hy ω) t
    refine ⟨L' t, fun u hu => max_le (hL0 t) ?_⟩
    have h1 := (hb m u hu).2.2; have h2 := (hband u hu).1
    linarith [hL' hu]
  have stepR : ∀ m : ℕ, (∀ t, Measurable[mm t] fun ω => (iter (Y ω) a m).1 t) →
      ∀ t, Measurable[mm t] fun ω => (iter (Y ω) a m).2 t := by
    intro m hm t
    simp_rw [iter_snd]
    refine rsup_measurable (H := fun ω u => max 0 ((iter (Y ω) a m).1 u - Y ω u))
      (fun ω s => continuousWithinAt_const.max (((iter_rc (hy ω) m s).1).sub ((hy ω).rc s)))
      (fun ω => bR m ω t) (fun s hs => ?_)
    exact measurable_const.max (((hm s).mono (hmm hs) le_rfl).sub ((hY s).mono (hmm hs) le_rfl))
  induction n with
  | zero =>
    have h0 : ∀ t, Measurable[mm t] fun ω => (iter (Y ω) a 0).1 t := fun t => measurable_const
    exact fun t => ⟨h0 t, stepR 0 h0 t⟩
  | succ n ih =>
    have h1 : ∀ t, Measurable[mm t] fun ω => (iter (Y ω) a (n + 1)).1 t := by
      intro t
      simp_rw [iter_fst_succ]
      refine rsup_measurable (H := fun ω u => max 0 (Y ω u + (iter (Y ω) a n).2 u - a))
        (fun ω s => continuousWithinAt_const.max ((((hy ω).rc s).add
          ((iter_rc (hy ω) n s).2)).sub continuousWithinAt_const))
        (fun ω => bL n ω t) (fun s hs => ?_)
      exact measurable_const.max ((((hY s).mono (hmm hs) le_rfl).add
        (((ih s).2).mono (hmm hs) le_rfl)).sub measurable_const)
    exact fun t => ⟨h1 t, stepR (n + 1) h1 t⟩

private theorem Lst_measurable (hmm : Monotone mm) (hy : ∀ ω, PathHyp (Y ω) a)
    (hY : ∀ s, Measurable[mm s] fun ω => Y ω s) (t : ℝ) :
    Measurable[mm t] (fun ω => Lst (Y ω) a t) ∧ Measurable[mm t] (fun ω => Rst (Y ω) a t) :=
  ⟨Measurable.iSup fun n => (iter_measurable hmm hy hY n t).1,
    Measurable.iSup fun n => (iter_measurable hmm hy hY n t).2⟩

end Meas

end Kyprianou.Ch08.StorageV2.DeterministicConstruction
end ProofAux

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : Ω → ℝ → ℝ) (a : ℝ)
    (hy : ∀ ω, PathHyp (Y ω) a) (hY : ∀ t, Measurable (fun ω => Y ω t)) (t : ℝ) :
    Measurable (fun ω => Lst (Y ω) a t) ∧ Measurable (fun ω => Rst (Y ω) a t) := by
  exact Lst_measurable (mm := fun _ => m) (fun _ _ _ => le_rfl) hy hY t
