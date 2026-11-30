-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.Trace.qn_fifo
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:00:50.11509+00:00
-- url     : https://prove2.me/submissions/566df281-079e-42fc-8d50-960c11cb03e3

import Theorems.hex_26.hex_21.Thm_BramsonQueueing_FIFOKelly_Trace_qn_equations

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal
open BramsonQueueing.FIFOKelly

namespace BQ4_TF

def Rel {K : ℕ} (a b : Fin K × ℝ) : Prop := b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

noncomputable def oc {K : ℕ} (l : List (Fin K × ℝ)) (a : ℝ) (k : Fin K) : ℕ :=
  (l.filter fun q => q.1 = k ∧ a ≤ q.2).length

lemma oc_append {K : ℕ} (l l' : List (Fin K × ℝ)) (a : ℝ) (k : Fin K) :
    oc (l ++ l') a k = oc l a k + oc l' a k := by
  simp [oc, List.filter_append]

lemma oc_perm {K : ℕ} {l l' : List (Fin K × ℝ)} (h : l.Perm l') (a : ℝ) (k : Fin K) :
    oc l a k = oc l' a k := by
  unfold oc; exact (h.filter _).length_eq

lemma oc_map_age {K : ℕ} (l : List (Fin K × ℝ)) (a dt : ℝ) (k : Fin K) :
    oc (l.map (fun q => (q.1, q.2 + dt))) (a + dt) k = oc l a k := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [oc, List.map_cons, List.filter_cons] at ih ⊢
    have : (a + dt ≤ b.2 + dt) ↔ a ≤ b.2 := by constructor <;> intro h <;> linarith
    split_ifs <;> simp_all

lemma oc_eraseP_ne {K : ℕ} (l : List (Fin K × ℝ)) (a : ℝ) (k k' : Fin K) (h : k' ≠ k) :
    oc (l.eraseP (fun q => q.1 = k')) a k = oc l a k := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b.1 = k'
    · have : b.1 ≠ k := hb ▸ h
      simp [hb, oc, List.filter_cons, h]
    · simp only [List.eraseP_cons, hb, decide_false, cond_false]
      simp only [oc, List.filter_cons] at ih ⊢
      split_ifs <;> simp_all

lemma oc_zero_of_lt {K : ℕ} (l : List (Fin K × ℝ)) (a c : ℝ) (k : Fin K)
    (hc : c < a) (hl : ∀ q ∈ l, q.1 = k → q.2 ≤ c) : oc l a k = 0 := by
  unfold oc
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have := hl q hq
  simp only [decide_eq_true_eq, not_and, not_le]
  intro h1; have := this h1; linarith

lemma oc_eraseP_eq {K : ℕ} (l : List (Fin K × ℝ)) (hl : l.Pairwise Rel) (a : ℝ) (k : Fin K) :
    oc (l.eraseP (fun q => q.1 = k)) a k = oc l a k - 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hb : b.1 = k
    · simp only [List.eraseP_cons, hb, decide_true, cond_true]
      by_cases hab : a ≤ b.2
      · simp [oc, List.filter_cons, hb, hab]
      · push Not at hab
        have h0 : oc l a k = 0 := by
          apply oc_zero_of_lt l a b.2 k hab
          intro q hq _
          rcases hl.1 q hq with h | h
          · exact le_of_lt h
          · exact le_of_eq h.1.symm
        have h1 : oc (b :: l) a k = 0 := by
          simp only [oc, List.filter_cons, hb, not_le.mpr hab, and_false, decide_false]
          simpa [oc] using h0
        rw [h0, h1]
    · simp only [List.eraseP_cons, hb, decide_false, cond_false]
      have := ih hl.2
      unfold oc at this ⊢
      rw [List.filter_cons, List.filter_cons]
      simp only [hb, false_and, decide_false, Bool.false_eq_true, if_false]
      exact this

lemma oc_foldl {K : ℕ} (L : List (Fin K)) (hL : L.Nodup) (l : List (Fin K × ℝ))
    (hl : l.Pairwise Rel) (a : ℝ) (k : Fin K) :
    oc (L.foldl (fun qs k' => qs.eraseP (fun q => q.1 = k')) l) a k =
      oc l a k - (if k ∈ L then 1 else 0) := by
  induction L generalizing l with
  | nil => simp
  | cons b L ih =>
    rw [List.nodup_cons] at hL
    rw [List.foldl_cons, ih hL.2 _ (hl.sublist (List.eraseP_sublist))]
    by_cases hbk : b = k
    · subst hbk
      rw [oc_eraseP_eq _ hl]; simp [hL.1]
    · rw [oc_eraseP_ne _ _ _ _ hbk]
      simp [hbk, Ne.symm hbk]

lemma oc_arrivals {K : ℕ} (g : Fin K → ℕ) (a : ℝ) (ha : 0 < a) (k : Fin K) :
    oc ((Finset.univ : Finset (Fin K)).toList.flatMap
      (fun k' => List.replicate (g k') (k', (0 : ℝ)))) a k = 0 := by
  unfold oc
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_flatMap] at hq
  obtain ⟨k', _, hq⟩ := hq
  rw [List.mem_replicate] at hq
  rw [hq.2]; simp; intro _; exact ha

lemma oc_all {K : ℕ} (l : List (Fin K × ℝ)) (a : ℝ) (k : Fin K) (hl : ∀ q ∈ l, a ≤ q.2) :
    oc l a k = (l.filter fun q => q.1 = k).length := by
  unfold oc
  congr 1
  apply List.filter_congr
  intro q hq
  simp [hl q hq]

lemma oc_le {K : ℕ} (l : List (Fin K × ℝ)) (a : ℝ) (k : Fin K) :
    oc l a k ≤ (l.filter fun q => q.1 = k).length := by
  unfold oc
  apply List.Sublist.length_le
  apply List.monotone_filter_right
  intro q h; simp at h ⊢; exact h.1

lemma find_oldest {K : ℕ} (P : Fin K × ℝ → Bool) (l : List (Fin K × ℝ)) (hl : l.Pairwise Rel)
    (b c : Fin K × ℝ) (hb : l.find? P = some b) (hc : c ∈ l) (hPc : P c = true) : c.2 ≤ b.2 := by
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    rw [List.pairwise_cons] at hl
    by_cases hd : P d = true
    · rw [List.find?_cons_of_pos hd] at hb
      cases hb
      rcases List.mem_cons.1 hc with h | h
      · rw [h]
      · rcases hl.1 c h with h' | h'
        · exact le_of_lt h'
        · exact le_of_eq h'.1.symm
    · rw [List.find?_cons_of_neg (by simpa using hd)] at hb
      rcases List.mem_cons.1 hc with h | h
      · subst h; exact absurd hPc hd
      · exact ih hl.2 hb h

section trace
variable {K J : ℕ} {Ω : Type} {p : Parameters K J} {U : Primitives K Ω} {ω : Ω}
  {f : RawState K → Fin K → ℝ} {x0 : RawState K} {q : ℝ≥0 → RawState K} {e : EventTrace K}

lemma time_mono (hR : RealizesTrace p U ω f x0 q e) : Monotone e.time := by
  apply monotone_nat_of_le_succ
  intro n; rw [hR.2.2.2.2.1 n]; exact le_self_add

lemma idx_spec (hR : RealizesTrace p U ω f x0 q e) (u : ℝ) :
    e.time (eventIndex e u) ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < e.time (eventIndex e u + 1) := by
  have hne : {n | ENNReal.ofReal u < e.time (n+1)}.Nonempty := by
    have h := hR.2.2.2.1
    have : ∀ᶠ n in atTop, ENNReal.ofReal u < e.time n :=
      h.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)
    obtain ⟨N, hN⟩ := this.exists_forall_of_atTop
    exact ⟨N, hN (N+1) (by omega)⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨?_, hmem⟩
  unfold eventIndex
  rcases Nat.eq_zero_or_pos (sInf {n | ENNReal.ofReal u < e.time (n+1)}) with h0 | hpos
  · rw [h0, hR.1]; exact zero_le
  · obtain ⟨m, hm⟩ : ∃ m, sInf {n | ENNReal.ofReal u < e.time (n+1)} = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hm]
    have : m ∉ {n | ENNReal.ofReal u < e.time (n+1)} := by
      intro hm'; have := Nat.sInf_le hm'; omega
    simpa using this

lemma idx_eq (hR : RealizesTrace p U ω f x0 q e) (u : ℝ) (n : ℕ)
    (h1 : e.time n ≤ ENNReal.ofReal u) (h2 : ENNReal.ofReal u < e.time (n+1)) :
    eventIndex e u = n := by
  have hs := idx_spec hR u
  have hm := time_mono hR
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hm (show eventIndex e u + 1 ≤ n by omega)
    exact absurd (lt_of_lt_of_le hs.2 this) (not_lt.2 h1)
  · have := hm (show n + 1 ≤ eventIndex e u by omega)
    exact absurd (lt_of_lt_of_le h2 this) (not_lt.2 hs.1)

lemma idx_mono (hR : RealizesTrace p U ω f x0 q e) {u w : ℝ} (h : u ≤ w) :
    eventIndex e u ≤ eventIndex e w := by
  have hu := idx_spec hR u
  have hw := idx_spec hR w
  by_contra hlt; push Not at hlt
  have := time_mono hR (show eventIndex e w + 1 ≤ eventIndex e u by omega)
  have h3 : ENNReal.ofReal w < ENNReal.ofReal u :=
    lt_of_lt_of_le hw.2 (le_trans this hu.1)
  exact absurd (ENNReal.ofReal_le_ofReal h) (not_le.2 h3)

lemma idx_fin (hR : RealizesTrace p U ω f x0 q e) (u : ℝ) : e.time (eventIndex e u) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (idx_spec hR u).1

lemma q_eq (hR : RealizesTrace p U ω f x0 q e) (u : ℝ) (hu : 0 ≤ u) :
    q (Real.toNNReal u) = advance p (e.state (eventIndex e u))
      (u - (e.time (eventIndex e u)).toReal) := by
  have hs := idx_spec hR u
  have := hR.2.2.2.2.2.2.2 (Real.toNNReal u) (eventIndex e u) hs.1 hs.2
  rw [this, Real.coe_toNNReal _ hu]

lemma valid_of_fin (hR : RealizesTrace p U ω f x0 q e) (n : ℕ) (h : e.time n ≠ ⊤) :
    ValidState p (e.state n) := hR.2.2.2.2.2.1 n h

lemma time_succ_toReal (hR : RealizesTrace p U ω f x0 q e) (n : ℕ) (h : e.time (n+1) ≠ ⊤) :
    (e.time (n+1)).toReal = (e.time n).toReal + (nextEvent p (e.state n)).toReal := by
  have h1 := hR.2.2.2.2.1 n
  rw [h1] at h ⊢
  exact ENNReal.toReal_add (ENNReal.add_ne_top.1 h).1 (ENNReal.add_ne_top.1 h).2

lemma nextRaw_r_eq (x : RawState K) (c : Counters K) (dt : ℝ) :
    (nextRaw p U ω f x c dt).r = f ⟨(nextRaw p U ω f x c dt).jobs, (nextRaw p U ω f x c dt).u,
      (nextRaw p U ω f x c dt).v, fun _ => 0⟩ := rfl

lemma nextRaw_jobs_eq (x : RawState K) (c : Counters K) (dt : ℝ) :
    (nextRaw p U ω f x c dt).jobs = nextJobs p U ω x c dt := rfl

lemma nextCounters_departed_eq (x : RawState K) (c : Counters K) (dt : ℝ) (k : Fin K) :
    (nextCounters p U ω x c dt).departed k = c.departed k + if k ∈ completed x dt then 1 else 0 := by
  unfold nextCounters; rfl

lemma old_inv (hR : RealizesTrace p U ω f x0 q e) (t : ℝ) (ht : 0 ≤ t) (M : Fin K → ℕ)
    (hM : ∀ k, M k = (e.counters (eventIndex e t)).departed k +
      queueCount (e.state (eventIndex e t)) k) :
    ∀ n, eventIndex e t ≤ n → e.time n ≠ ⊤ → ∀ k,
      oc (e.state n).jobs ((e.time n).toReal - t) k = M k - (e.counters n).departed k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro hfin k
    have hv := valid_of_fin hR _ hfin
    rw [oc_all, hM k]
    · unfold queueCount; omega
    · intro b hb
      have h1 := hv.1 b hb
      have h2 : (e.time (eventIndex e t)).toReal ≤ t := by
        have := (idx_spec hR t).1
        exact ENNReal.toReal_le_of_le_ofReal ht this
      linarith
  | succ n hn ih =>
    intro hfin k
    have hfin' : e.time n ≠ ⊤ := ne_top_of_le_ne_top hfin (time_mono hR (Nat.le_succ n))
    have hv := valid_of_fin hR _ hfin'
    obtain ⟨hs, hc⟩ := hR.2.2.2.2.2.2.1 n hfin
    have ht' : t < (e.time (n+1)).toReal := by
      have h1 := (idx_spec hR t).2
      have h2 := time_mono hR (show eventIndex e t + 1 ≤ n + 1 by omega)
      exact (ENNReal.ofReal_lt_iff_lt_toReal ht hfin).1 (lt_of_lt_of_le h1 h2)
    have htime := time_succ_toReal hR n hfin
    rw [hs, hc, nextRaw_jobs_eq, nextCounters_departed_eq]
    set dt := (nextEvent p (e.state n)).toReal with hdt
    unfold nextJobs
    simp only
    rw [oc_perm (List.mergeSort_perm _ _), oc_append]
    have hthr : (e.time (n+1)).toReal - t = ((e.time n).toReal - t) + dt := by rw [htime]; ring
    rw [hthr, oc_map_age, oc_arrivals _ _ (by linarith), oc_foldl _ (Finset.nodup_toList _) _ hv.2.1,
      ih hfin' k]
    simp only [Finset.mem_toList]
    split_ifs <;> omega

end trace

section fifo
variable {K J : ℕ} {Ω : Type} {p : Parameters K J} {U : Primitives K Ω} {ω : Ω}
  {f : RawState K → Fin K → ℝ} {x0 : RawState K} {q : ℝ≥0 → RawState K} {e : EventTrace K}

lemma r_succ_eq (hR : RealizesTrace p U ω f x0 q e)
    (hign : ∀ y y' : RawState K, y.jobs = y'.jobs → y.u = y'.u → y.v = y'.v → f y = f y')
    (m : ℕ) (hfin : e.time (m+1) ≠ ⊤) : (e.state (m+1)).r = f (e.state (m+1)) := by
  have hs := (hR.2.2.2.2.2.2.1 m hfin).1
  rw [hs, nextRaw_r_eq]
  exact hign _ _ rfl rfl rfl

lemma served_old (hR : RealizesTrace p U ω f x0 q e)
    (hF : ∀ y, ValidState p y → ∀ k, f y k =
      if ((y.jobs.find? (fun q => p.data.p q.1 = p.data.p k)).map Prod.fst) = some k then 1 else 0)
    (hign : ∀ y y' : RawState K, y.jobs = y'.jobs → y.u = y'.u → y.v = y'.v → f y = f y')
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : eventIndex e t ≤ n) (hfin : e.time n ≠ ⊤)
    (j : Fin J) (k'' : Fin K) (hk'' : p.data.p k'' = j)
    (hold : 0 < oc (e.state n).jobs ((e.time n).toReal - t) k'') :
    (∀ k', p.data.p k' = j → 0 < (e.state n).r k' →
      0 < oc (e.state n).jobs ((e.time n).toReal - t) k') ∧
    (∑ k', if p.data.p k' = j then (e.state n).r k' else 0) = 1 := by
  have hv := valid_of_fin hR n hfin
  obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hold
  rw [List.mem_filter] at hc
  have hc2 : c.1 = k'' ∧ (e.time n).toReal - t ≤ c.2 := by simpa using hc.2
  refine ⟨?_, ?_⟩
  · intro k' hk' hr
    cases n with
    | zero =>
      have h4 := hv.2.2.2.1 k'
      by_cases hq : queueCount (e.state 0) k' = 0
      · rw [if_pos hq] at h4; linarith [h4.2]
      · rw [oc_all]
        · unfold queueCount at hq; omega
        · intro b hb; have := hv.1 b hb; rw [hR.1]; simp; linarith
    | succ m =>
      have hr' := hF _ hv k'
      rw [← r_succ_eq hR hign m hfin] at hr'
      rw [hr'] at hr
      split_ifs at hr with hfind
      · obtain ⟨b, hb, hb1⟩ := Option.map_eq_some_iff.1 hfind
        have hbm := List.mem_of_find?_eq_some hb
        have hle := find_oldest _ _ hv.2.1 b c hb hc.1 (by simp [hc2.1, hk'', hk'])
        apply List.length_pos_of_mem (a := b)
        rw [List.mem_filter]
        refine ⟨hbm, ?_⟩
        simp only [decide_eq_true_eq]
        exact ⟨hb1, le_trans hc2.2 hle⟩
      · linarith
  · rw [hv.2.2.2.2 j, if_pos]
    exact ⟨c, hc.1, by rw [hc2.1]; exact hk''⟩

end fifo

section analytic
variable {K J : ℕ} {Ω : Type} {p : Parameters K J} {U : Primitives K Ω} {ω : Ω}
  {f : RawState K → Fin K → ℝ} {x0 : RawState K} {q : ℝ≥0 → RawState K} {e : EventTrace K}

lemma r_bound (hqv : ∀ s, ValidState p (q s)) (w : ℝ) (k : Fin K) :
    0 ≤ (q (Real.toNNReal w)).r k ∧ (q (Real.toNNReal w)).r k ≤ 1 := by
  have h := (hqv (Real.toNNReal w)).2.2.2.1 k
  split_ifs at h with hq
  · rw [h.2]; norm_num
  · exact ⟨h.2.1, h.2.2⟩

lemma r_trace (hR : RealizesTrace p U ω f x0 q e) (w : ℝ) (hw : 0 ≤ w) (k : Fin K) :
    (q (Real.toNNReal w)).r k = (e.state (eventIndex e w)).r k := by
  rw [q_eq hR w hw]; rfl

lemma r_ii (hR : RealizesTrace p U ω f x0 q e) (hqv : ∀ s, ValidState p (q s)) (k : Fin K)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun w => (q (Real.toNNReal w)).r k) volume a b := by
  rw [intervalIntegrable_iff]
  have hmono : Monotone (fun w : ℝ => eventIndex e w) := fun u w h => idx_mono hR h
  have hG : Measurable (fun w : ℝ => (e.state (eventIndex e w)).r k) :=
    (measurable_from_nat (f := fun n => (e.state n).r k)).comp hmono.measurable
  have hsub : Set.uIoc a b ⊆ Ici 0 := by
    intro z hz
    rw [Set.mem_uIoc] at hz
    rcases hz with hz | hz
    · exact le_of_lt (lt_of_le_of_lt ha hz.1)
    · exact le_of_lt (lt_of_le_of_lt hb hz.1)
  refine IntegrableOn.of_bound ?_ ?_ 1 ?_
  · exact measure_Ioc_lt_top
  · apply hG.aestronglyMeasurable.congr
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.of_forall (fun z hz => (r_trace hR z (hsub hz) k).symm)
  · exact Filter.Eventually.of_forall (fun z => by
      have := r_bound hqv z k
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)

lemma T_sub (hR : RealizesTrace p U ω f x0 q e) (hqv : ∀ s, ValidState p (q s)) (k : Fin K)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ w in (0:ℝ)..b, (q (Real.toNNReal w)).r k) - (∫ w in (0:ℝ)..a, (q (Real.toNNReal w)).r k) =
      ∫ w in a..b, (q (Real.toNNReal w)).r k :=
  intervalIntegral.integral_interval_sub_left (r_ii hR hqv k 0 b le_rfl hb) (r_ii hR hqv k 0 a le_rfl ha)

lemma T_lin (hR : RealizesTrace p U ω f x0 q e) (hqv : ∀ s, ValidState p (q s)) (k : Fin K)
    (n : ℕ) (a w : ℝ) (ha : 0 ≤ a) (haw : a ≤ w) (h1 : e.time n ≤ ENNReal.ofReal a)
    (h2 : ENNReal.ofReal w ≤ e.time (n+1)) :
    (∫ z in (0:ℝ)..w, (q (Real.toNNReal z)).r k) - (∫ z in (0:ℝ)..a, (q (Real.toNNReal z)).r k) =
      (e.state n).r k * (w - a) := by
  rw [T_sub hR hqv k a w ha (le_trans ha haw)]
  have : ∫ z in a..w, (q (Real.toNNReal z)).r k = ∫ z in a..w, (e.state n).r k := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton w).ae_notMem volume] with z hz hzI
    rw [Set.uIoc_of_le haw, Set.mem_Ioc] at hzI
    have hzw : z < w := lt_of_le_of_ne hzI.2 (by simpa using hz)
    have hz0 : 0 ≤ z := le_of_lt (lt_of_le_of_lt ha hzI.1)
    rw [r_trace hR z hz0 k, idx_eq hR z n]
    · exact le_trans h1 (ENNReal.ofReal_le_ofReal (le_of_lt hzI.1))
    · exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hzw) h2
  rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma T_mono (hqv : ∀ s, ValidState p (q s)) (k : Fin K) (a b : ℝ) (hab : a ≤ b) :
    0 ≤ ∫ w in a..b, (q (Real.toNNReal w)).r k :=
  intervalIntegral.integral_nonneg hab (fun z _ => (r_bound hqv z k).1)

end analytic

lemma qc_advance {K J : ℕ} (p : Parameters K J) (x : RawState K) (dt : ℝ) (k : Fin K) :
    queueCount (advance p x dt) k = queueCount x k := by
  unfold queueCount advance
  simp only
  rw [List.filter_map, List.length_map]
  rfl

lemma cs_strict {K : ℕ} {Ω : Type} (U : Primitives K Ω) (ω : Ω) (x : RawState K) (k : Fin K)
    (hd : ∀ n, 0 < U.draw 1 k n ω) (hv : queueCount x k ≠ 0 → 0 < x.v k) :
    StrictMono (cumulativeService U ω x k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold cumulativeService
  by_cases hq : queueCount x k = 0
  · simp only [hq, if_true]
    rw [Finset.sum_range_succ]; linarith [hd n]
  · simp only [hq, if_false]
    cases n with
    | zero => simp; exact hv hq
    | succ m =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ]; linarith [hd m]

theorem fifo_main {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hf : FIFOdiscipline N) (ω : Ω) (hω : GoodPrimitives N.parameters N.primitives ω) (x : S) :
    FIFO N.parameters (networkPaths N x ω) := by
  intro t ht k
  have hR : RealizesTrace N.parameters N.primitives ω N.discipline (N.coordinates x).val
      (fun s => (N.coordinates (N.process.path x s ω)).val) (N.trace x ω) := N.dynamics ω hω x
  have hqv : ∀ s, ValidState N.parameters ((fun s => (N.coordinates (N.process.path x s ω)).val) s) :=
    fun s => (N.coordinates _).property
  have hQN := BramsonQueueing.FIFOKelly.Trace.qn_equations N ω hω x
  have hF : ∀ y, ValidState N.parameters y → ∀ k, N.discipline y k =
      if ((y.jobs.find? (fun q => N.parameters.data.p q.1 = N.parameters.data.p k)).map Prod.fst)
        = some k then 1 else 0 := by
    intro y hy k
    have := hf (N.coordinates.symm ⟨y, hy⟩) k
    have h2 : N.coordinates (N.coordinates.symm ⟨y, hy⟩) = ⟨y, hy⟩ := Equiv.apply_symm_apply _ _
    rw [h2] at this
    exact this
  have hign := N.discipline_ignores_r
  have hx0v : ValidState N.parameters (N.coordinates x).val := (N.coordinates x).property
  have hcs : ∀ k', StrictMono (cumulativeService N.primitives ω (N.coordinates x).val k') := by
    intro k'
    apply cs_strict _ _ _ _ (fun n => hω.2.1 k' n)
    intro hq
    have := hx0v.2.2.2.1 k'
    rw [if_neg hq] at this; exact this.1

  let cs := fun k' n => cumulativeService N.primitives ω (N.coordinates x).val k' n
  let T := fun w k' => (networkPaths N x ω).T w k'
  let Dc := fun w k' => ((N.trace x ω).counters (eventIndex (N.trace x ω) w)).departed k'
  have hbr : ∀ w, 0 ≤ w → ∀ k', cs k' (Dc w k') ≤ T w k' ∧ T w k' < cs k' (Dc w k' + 1) :=
    fun w hw k' => (hQN.2 w hw k').2.2.2.1
  have hemp : ∀ w, 0 ≤ w → ∀ k', queueCount ((N.trace x ω).state (eventIndex (N.trace x ω) w)) k' = 0 →
      T w k' = cs k' (Dc w k') := by
    intro w hw k' hz
    apply (hQN.2 w hw k').2.2.2.2.1
    exact (congrArg (fun y => queueCount y k') (q_eq hR w hw)).trans ((qc_advance _ _ _ _).trans hz)
  let M : Fin K → ℕ := fun k' => queueCount (N.coordinates x).val k' +
    (((N.trace x ω).counters (eventIndex (N.trace x ω) t)).external k' +
    ∑ l, routingCount N.primitives ω l k' (Dc t l))
  have hM : ∀ k', M k' = ((N.trace x ω).counters (eventIndex (N.trace x ω) t)).departed k' +
      queueCount ((N.trace x ω).state (eventIndex (N.trace x ω) t)) k' := by
    intro k'
    have h1 := (hQN.2 t ht k').1
    have h2 : queueCount (stateAt N x ω t) k' = queueCount ((N.trace x ω).state (eventIndex (N.trace x ω) t)) k' := by
      exact (congrArg (fun y => queueCount y k') (q_eq hR t ht)).trans (qc_advance _ _ _ _)
    rw [h2] at h1
    have h3 : ((M k' : ℕ) : ℝ) = (((N.trace x ω).counters (eventIndex (N.trace x ω) t)).departed k' +
      queueCount ((N.trace x ω).state (eventIndex (N.trace x ω) t)) k' : ℕ) := by
      simp only [M, Nat.cast_add, Nat.cast_sum]
      unfold departedAt externalAt at h1
      linarith
    exact_mod_cast h3
  let j := N.parameters.data.p k
  let W := (networkPaths N x ω).W t j
  have hW : W = ∑ k', if N.parameters.data.p k' = j then cs k' (M k') - T t k' else 0 := rfl
  let h := fun k' u => cs k' (M k') - T u k'
  let claim := fun u => (∀ k', N.parameters.data.p k' = j → 0 ≤ h k' u) ∧
    (∑ k', if N.parameters.data.p k' = j then h k' u else 0) = W - (u - t)
  have hbase : claim t := by
    refine ⟨?_, ?_⟩
    · intro k' _
      have hb := hbr t ht k'
      by_cases hz : queueCount ((N.trace x ω).state (eventIndex (N.trace x ω) t)) k' = 0
      · have := hemp t ht k' hz
        have hMk : M k' = Dc t k' := by rw [hM k', hz]; rfl
        show 0 ≤ cs k' (M k') - T t k'
        rw [hMk, this]; simp
      · have hMk : Dc t k' + 1 ≤ M k' := by rw [hM k']; show _ + 1 ≤ Dc t k' + _; omega
        have := (hcs k').monotone hMk
        show 0 ≤ cs k' (M k') - T t k'
        linarith [hb.2]
    · show _ = W - (t - t)
      rw [sub_self, sub_zero]; rfl
  have hWnn : 0 ≤ W := by
    have := hbase.2
    rw [sub_self, sub_zero] at this
    rw [← this]
    apply Finset.sum_nonneg
    intro k' _
    split_ifs with hk'
    · exact hbase.1 k' hk'
    · exact le_rfl
  let ss := t + W
  have hstep : ∀ n, ∀ u, t ≤ u → u ≤ ss → ENNReal.ofReal u ≤ (N.trace x ω).time n → claim u := by
    intro n
    induction n with
    | zero =>
      intro u htu _ hun
      have h0 : (N.trace x ω).time 0 = 0 := hR.1
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hun
      have : u = t := by linarith
      rw [this]; exact hbase
    | succ n ih =>
      intro u htu hus hun
      by_cases h0 : ENNReal.ofReal u ≤ (N.trace x ω).time n
      · exact ih u htu hus h0
      push Not at h0
      rcases eq_or_lt_of_le htu with hut | hut
      · rw [← hut]; exact hbase
      have hfin : (N.trace x ω).time n ≠ ⊤ := ne_top_of_lt h0
      have hu0 : 0 < u := lt_of_le_of_lt ht hut
      have hτu : ((N.trace x ω).time n).toReal < u := ENNReal.toReal_lt_of_lt_ofReal h0
      let a := max t ((N.trace x ω).time n).toReal
      have ha0 : 0 ≤ a := le_trans ht (le_max_left _ _)
      have hau : a < u := max_lt hut hτu
      have h1 : (N.trace x ω).time n ≤ ENNReal.ofReal a := by
        calc (N.trace x ω).time n = ENNReal.ofReal ((N.trace x ω).time n).toReal := (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal (le_max_right _ _)
      have hidxw : ∀ w, a ≤ w → w < u → eventIndex (N.trace x ω) w = n := by
        intro w haw hwu
        apply idx_eq hR w n (le_trans h1 (ENNReal.ofReal_le_ofReal haw))
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hu0).2 hwu) hun
      have haidx : eventIndex (N.trace x ω) a = n := hidxw a le_rfl hau
      have hclaim_a : claim a := by
        rcases le_total ((N.trace x ω).time n).toReal t with hτt | hτt
        · have : a = t := max_eq_left hτt
          rw [this]; exact hbase
        · apply ih a (le_max_left _ _) (le_trans (le_of_lt hau) hus)
          have : a = ((N.trace x ω).time n).toReal := max_eq_right hτt
          rw [this, ENNReal.ofReal_toReal hfin]
      have hn_ge : eventIndex (N.trace x ω) t ≤ n := haidx ▸ idx_mono hR (le_max_left _ _)
      have hlin : ∀ k', ∀ w, a ≤ w → w ≤ u → T w k' - T a k' = ((N.trace x ω).state n).r k' * (w - a) := by
        intro k' w haw hwu
        exact T_lin hR hqv k' n a w ha0 haw h1
          (le_trans (ENNReal.ofReal_le_ofReal hwu) hun)
      have hinv := old_inv hR t ht M hM n hn_ge hfin
      have hDw : ∀ w, a ≤ w → w < u → ∀ k', Dc w k' = ((N.trace x ω).counters n).departed k' := by
        intro w haw hwu k'
        show ((N.trace x ω).counters (eventIndex (N.trace x ω) w)).departed k' = _
        rw [hidxw w haw hwu]
      by_cases hA : ∃ k'', N.parameters.data.p k'' = j ∧ ((N.trace x ω).counters n).departed k'' < M k''
      · obtain ⟨k'', hk'', hlt⟩ := hA
        have hold : 0 < oc ((N.trace x ω).state n).jobs (((N.trace x ω).time n).toReal - t) k'' := by
          rw [hinv k'']; omega
        obtain ⟨hserv, hsum⟩ := served_old hR hF hign t ht n hn_ge hfin j k'' hk'' hold
        refine ⟨?_, ?_⟩
        · intro k' hk'
          have hv := valid_of_fin hR n hfin
          have hr0 : 0 ≤ ((N.trace x ω).state n).r k' := by
            have := hv.2.2.2.1 k'
            split_ifs at this
            · rw [this.2]
            · exact this.2.1
          have hu := hlin k' u (le_of_lt hau) le_rfl
          have hha := hclaim_a.1 k' hk'
          rcases eq_or_lt_of_le hr0 with hr | hr
          · show 0 ≤ cs k' (M k') - T u k'
            have : 0 ≤ cs k' (M k') - T a k' := hha
            rw [← hr] at hu; linarith
          · have hold' := hserv k' hk' hr
            rw [hinv k'] at hold'
            have hDM : ((N.trace x ω).counters n).departed k' + 1 ≤ M k' := by omega
            have hcsm := (hcs k').monotone hDM
            have hpos : ∀ w, a ≤ w → w < u → 0 < cs k' (M k') - T a k' - ((N.trace x ω).state n).r k' * (w - a) := by
              intro w haw hwu
              have hb := (hbr w (le_trans ha0 haw) k').2
              rw [hDw w haw hwu k'] at hb
              have := hlin k' w haw (le_of_lt hwu)
              have hcsm' : cs k' (((N.trace x ω).counters n).departed k' + 1) ≤ cs k' (M k') := hcsm
              linarith
            show 0 ≤ cs k' (M k') - T u k'
            by_contra hneg
            push Not at hneg
            set δ := -(cs k' (M k') - T u k') with hδ
            have hδp : 0 < δ := by linarith
            set r := ((N.trace x ω).state n).r k'
            let w := max a (u - δ / (2 * r))
            have hw1 : a ≤ w := le_max_left _ _
            have hwu : w < u := max_lt hau (by
              have : 0 < δ / (2 * r) := by positivity
              linarith)
            have hp := hpos w hw1 hwu
            have hw2 : u - δ / (2 * r) ≤ w := le_max_right _ _
            have hrw : r * (u - δ / (2 * r)) ≤ r * w := mul_le_mul_of_nonneg_left hw2 (le_of_lt hr)
            have hrr : r * (δ / (2 * r)) = δ / 2 := by field_simp
            nlinarith
        · show (∑ k', if N.parameters.data.p k' = j then cs k' (M k') - T u k' else 0) = W - (u - t)
          have hterm : ∀ k', (if N.parameters.data.p k' = j then cs k' (M k') - T u k' else 0) =
              (if N.parameters.data.p k' = j then h k' a else 0) -
              (if N.parameters.data.p k' = j then ((N.trace x ω).state n).r k' else 0) * (u - a) := by
            intro k'
            split_ifs
            · have := hlin k' u (le_of_lt hau) le_rfl
              show _ = cs k' (M k') - T a k' - _
              linarith
            · ring
          rw [Finset.sum_congr rfl (fun k' _ => hterm k'), Finset.sum_sub_distrib, ← Finset.sum_mul,
            hsum, hclaim_a.2]
          ring
      · push Not at hA
        exfalso
        have hza : ∀ k', N.parameters.data.p k' = j → h k' a = 0 := by
          intro k' hk'
          have hb := (hbr a ha0 k').1
          rw [hDw a le_rfl hau k'] at hb
          have hmono := (hcs k').monotone (hA k' hk')
          have hcsm' : cs k' (M k') ≤ cs k' (((N.trace x ω).counters n).departed k') := hmono
          have := hclaim_a.1 k' hk'
          show cs k' (M k') - T a k' = 0
          have : 0 ≤ cs k' (M k') - T a k' := this
          linarith
        have hs0 : (∑ k', if N.parameters.data.p k' = j then h k' a else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k' _
          split_ifs with hk'
          · exact hza k' hk'
          · rfl
        have := hclaim_a.2
        rw [hs0] at this
        have : a = ss := by show a = t + W; linarith
        linarith

  obtain ⟨n0, hn0⟩ : ∃ n, ENNReal.ofReal ss ≤ (N.trace x ω).time n := by
    have h := hR.2.2.2.1
    have : ∀ᶠ n in atTop, ENNReal.ofReal ss < (N.trace x ω).time n :=
      h.eventually (lt_mem_nhds ENNReal.ofReal_lt_top)
    obtain ⟨N0, hN0⟩ := this.exists_forall_of_atTop
    exact ⟨N0, le_of_lt (hN0 N0 le_rfl)⟩
  have hss : t ≤ ss := by show t ≤ t + W; linarith
  have hcl := hstep n0 ss hss le_rfl hn0
  have hsum0 : (∑ k', if N.parameters.data.p k' = j then h k' ss else 0) = 0 := by
    rw [hcl.2]; show W - (t + W - t) = 0; ring
  have hk0 : h k ss = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ => by
      split_ifs with hk'
      · exact hcl.1 k' hk'
      · exact le_rfl)).1 hsum0 k (Finset.mem_univ _)
    simpa [j] using this
  have hss0 : 0 ≤ ss := le_trans ht hss
  have hb := hbr ss hss0 k
  have hTk : T ss k = cs k (M k) := by
    have : cs k (M k) - T ss k = 0 := hk0
    linarith
  rw [hTk] at hb
  have hDle : Dc ss k ≤ M k := (hcs k).le_iff_le.1 hb.1
  have hMle : M k ≤ Dc ss k := Nat.lt_succ_iff.1 ((hcs k).lt_iff_lt.1 hb.2)
  have hDeq : Dc ss k = M k := le_antisymm hDle hMle
  have hZ0 : (networkPaths N x ω).Z 0 k = (queueCount (N.coordinates x).val k : ℝ) := by
    show (queueCount (stateAt N x ω 0) k : ℝ) = _
    rw [hQN.1]
  rw [hZ0]
  show ((Dc ss k : ℕ) : ℝ) = (queueCount (N.coordinates x).val k : ℝ) +
    (((((N.trace x ω).counters (eventIndex (N.trace x ω) t)).external k +
    ∑ l, routingCount N.primitives ω l k (Dc t l)) : ℕ) : ℝ)
  rw [hDeq]
  simp only [M, Nat.cast_add, Nat.cast_sum]

end BQ4_TF

theorem solution {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω) (hf : FIFOdiscipline N) :
    ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω) :=
  fun ω hω x => BQ4_TF.fifo_main N hf ω hω x
