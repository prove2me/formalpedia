-- Prove2me | solution 1 for Mata2024.Bridges.canonicalRawRationalCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:00:28.883799+00:00
-- url     : https://prove2.me/submissions/5f4de962-eecd-4df9-a57a-ce32819fdcf5

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Mathlib

set_option autoImplicit false
open Set Filter Topology Function MeasureTheory
open Kyprianou.Ch08.StorageV2.DeterministicConstruction

/-! Adapted from the measurable iteration in the accepted Avram
positive-barrier proof (Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d). -/

open scoped NNReal ENNReal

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

end Kyprianou.Ch08.StorageV2.DeterministicConstruction
end ProofAux

open scoped NNReal ENNReal
theorem solution (a : ℝ) (ha : 0 < a) :
    ∃ B : ℚ×(NNReal→ℝ) → ℝ×ℝ, Measurable B ∧
      ∀ (T : ℚ) (X : NNReal → ℝ), ProbabilityTheory.IsCadlag X →
        B (T,X) = (Lst (fun t => if t < 0 then 0 else X t.toNNReal) a (T : ℝ),
          Rst (fun t => if t < 0 then 0 else X t.toNNReal) a (T : ℝ)) := by
  let Ω := ℝ≥0→ℝ
  let Y (X : Ω) (q : ℝ) := if q < 0 then 0 else X q.toNNReal
  let Q (f : ℚ → ℝ) (t : ℚ) :=
    max (f t) (⨆ q : {q : ℚ // (q : ℝ) < (t : ℝ)}, f q)
  let UL (X : Ω) (R : ℚ → ℝ) : ℚ → ℝ := Q (fun s => max 0 (Y X s+R s-a))
  let UR (X : Ω) (L : ℚ → ℝ) : ℚ → ℝ := Q (fun s => max 0 (L s-Y X s))
  let D (X : Ω) (n : ℕ) : (ℚ→ℝ) × (ℚ→ℝ) :=
    Nat.rec (fun _ => 0,UR X (fun _ => 0))
      (fun _ p => (UL X p.2,UR X (UL X p.2))) n
  let B (p : ℚ×Ω) := (⨆ n, (D p.2 n).1 p.1, ⨆ n, (D p.2 n).2 p.1)
  have hYm (t : ℚ) : Measurable (fun X : Ω => Y X t) := by
    by_cases h : (t : ℝ) < 0
    · simpa only [Y,if_pos h] using (measurable_const (a := (0 : ℝ)))
    · simpa only [Y,if_neg h] using (measurable_pi_apply (Real.toNNReal (t : ℝ)) :
        Measurable (fun X : Ω => X (Real.toNNReal (t : ℝ))))
  have hQ (f : Ω → ℚ → ℝ) (hf : ∀ t, Measurable (fun X => f X t)) (t : ℚ) :
      Measurable (fun X => Q (f X) t) := (hf t).max (Measurable.iSup fun q => hf q.1)
  have hDm (n : ℕ) :
      (∀ t, Measurable (fun X => (D X n).1 t)) ∧ (∀ t, Measurable (fun X => (D X n).2 t)) := by
    have hu (f : Ω→ℚ→ℝ) (hf : ∀ t, Measurable (fun X => f X t)) (t : ℚ) :
        Measurable (fun X => UR X (f X) t) :=
      hQ (fun X s => max 0 (f X s-Y X s)) (fun s => measurable_const.max ((hf s).sub (hYm s))) t
    induction n with
    | zero => exact ⟨fun _ => measurable_const,hu (fun _ _ => 0) (fun _ => measurable_const)⟩
    | succ n ih =>
      have hL (t : ℚ) : Measurable (fun X => UL X (D X n).2 t) :=
        hQ (fun X s => max 0 (Y X s+(D X n).2 s-a))
          (fun s => measurable_const.max (((hYm s).add (ih.2 s)).sub_const a)) t
      exact ⟨hL,hu (fun X => UL X (D X n).2) hL⟩
  have hmB : Measurable B := by
    apply measurable_from_prod_countable_right
    intro T
    exact (Measurable.iSup (fun n => (hDm n).1 T)).prodMk (Measurable.iSup (fun n => (hDm n).2 T))
  refine ⟨B,hmB,fun T X hX => ?_⟩
  let y := Y X
  have hy : PathHyp y a := by
    simpa [y,Y] using Noba2021.Bridges.initialAtomPathHyp X hX 0 a ha
  have hD (n : ℕ) :
      (∀ t : ℚ, (D X n).1 t = (iter y a n).1 t) ∧ (∀ t : ℚ, (D X n).2 t = (iter y a n).2 t) := by
    have hu (n : ℕ) (f : ℚ→ℝ) (hf : ∀ s : ℚ,f s = (iter y a n).1 s) (t : ℚ) :
        UR X f t = (iter y a n).2 t := by
      have hRC (s : ℝ) : ContinuousWithinAt (fun u => max 0 ((iter y a n).1 u-y u)) (Ici s) s :=
        continuousWithinAt_const.max ((iter_rc hy n s).1.sub (hy.rc s))
      obtain ⟨L',R',hL',hR',hb,hband,hL0,hR0⟩ := band_bounds hy (t : ℝ)
      have hB (s : ℝ) (hs : s ≤ (t : ℝ)) : max 0 ((iter y a n).1 s-y s) ≤ R' t := by
        apply max_le (hR0 t)
        have h1 := (hb n s hs).1.2
        have h2 := (hband s hs).2
        linarith [hR' hs]
      rw [iter_snd,updR,rsup_eq_countable hRC hB]
      simp only [UR,Q,hf,y]
    induction n with
    | zero => exact ⟨fun _ => rfl,hu 0 (fun _ => 0) (fun _ => rfl)⟩
    | succ n ih =>
      have hL (t : ℚ) : UL X (D X n).2 t = (iter y a (n+1)).1 t := by
        have hRC (s : ℝ) : ContinuousWithinAt (fun u => max 0 (y u+(iter y a n).2 u-a)) (Ici s) s :=
          continuousWithinAt_const.max (((hy.rc s).add (iter_rc hy n s).2).sub continuousWithinAt_const)
        obtain ⟨L',R',hL',hR',hb,hband,hL0,hR0⟩ := band_bounds hy (t : ℝ)
        have hB (s : ℝ) (hs : s ≤ (t : ℝ)) : max 0 (y s+(iter y a n).2 s-a) ≤ L' t := by
          apply max_le (hL0 t)
          have h1 := (hb n s hs).2.2
          have h2 := (hband s hs).1
          linarith [hL' hs]
        rw [iter_fst_succ,updL,rsup_eq_countable hRC hB]
        simp only [UL,Q,ih.2,y]
      exact ⟨hL,hu (n+1) _ hL⟩
  change ((⨆ n, (D X n).1 T), (⨆ n,(D X n).2 T)) = (Lst y a (T : ℝ),Rst y a (T : ℝ))
  simp_rw [fun n => (hD n).1 T,fun n => (hD n).2 T]
  rfl
