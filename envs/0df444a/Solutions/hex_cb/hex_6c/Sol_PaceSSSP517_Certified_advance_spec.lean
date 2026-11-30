-- Prove2me | solution 1 for PaceSSSP517.Certified.advance_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:35:48.167275+00:00
-- url     : https://prove2.me/submissions/cb5f5f02-aec6-4220-ab59-71dffc7cef2d

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem xa_fold_count {n : ℕ} (G : WeightedGraph n) (s : ℝ) (a : State n) (ts : List (Round n))
    (σ : List (Edge n)) (z : FlagState n ts.length) :
    (σ.foldl (flagStep G s a ts) z).count =
      z.count + (σ.map (fun e => if fails G (roundAt ts ts.length).d e then 1 else 0)).sum := by
  induction σ generalizing z with
  | nil => simp
  | cons e σ ih => rw [List.foldl_cons, ih]; simp [flagStep]; ring
theorem xa_fold_W {n : ℕ} (G : WeightedGraph n) (s : ℝ) (a : State n) (ts : List (Round n))
    (σ : List (Edge n)) (z : FlagState n ts.length) :
    (σ.foldl (flagStep G s a ts) z).W =
      z.W + (σ.map (fun e => if fails G (roundAt ts ts.length).d e then edgeWeight G a e else 0)).sum := by
  induction σ generalizing z with
  | nil => simp
  | cons e σ ih => rw [List.foldl_cons, ih]; simp [flagStep]; ring
theorem xa_fold_buf {n : ℕ} (G : WeightedGraph n) (s : ℝ) (a : State n) (ts : List (Round n))
    (σ : List (Edge n)) (z : FlagState n ts.length) :
    (σ.foldl (flagStep G s a ts) z).buf =
      σ.foldl (bufferStep G s (roundAt ts ts.length).d) z.buf := by
  induction σ generalizing z with
  | nil => simp
  | cons e σ ih => rw [List.foldl_cons, ih]; simp [flagStep]
theorem xa_fold_max {n : ℕ} (G : WeightedGraph n) (s : ℝ) (a : State n) (ts : List (Round n))
    (σ : List (Edge n)) (z : FlagState n ts.length) (L : Fin ts.length) (ε : ℝ) :
    (σ.foldl (flagStep G s a ts) z).maxima L ≤ ε ↔
      z.maxima L ≤ ε ∧ ∀ e ∈ σ, (∑ j ∈ Finset.Icc (ts.length - (L.val + 1) + 1) ts.length,
        jump G (profile ts j) e) / (L.val + 1 : ℕ) ≤ ε := by
  induction σ generalizing z with
  | nil => simp
  | cons e σ ih =>
    rw [List.foldl_cons, ih]
    simp only [flagStep, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto
theorem xa_buf_all {n : ℕ} (G : WeightedGraph n) (s : ℝ) (d : Fin n → ℝ) :
    ∀ (σ : List (Edge n)) (B : Finset (Edge n)),
      ((B ∪ (σ.filter (fun e => decide (fails G d e))).toFinset).card : ℝ) ≤ s / 2 →
      σ.foldl (bufferStep G s d) (some B) = some (B ∪ (σ.filter (fun e => decide (fails G d e))).toFinset) := by
  intro σ
  induction σ with
  | nil => intro B _; simp
  | cons e σ ih =>
    intro B hB
    rw [List.foldl_cons]
    by_cases he : fails G d e
    · have hsub : insert e B ⊆ B ∪ ((e :: σ).filter (fun e => decide (fails G d e))).toFinset := by
        intro x hx; simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp [he]
        · exact Finset.mem_union_left _ hx
      have hc : ((insert e B).card : ℝ) ≤ s / 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) hB
      have hstep : bufferStep G s d (some B) e = some (insert e B) := by
        simp [bufferStep, he, hc]
      rw [hstep]
      have heq : insert e B ∪ (σ.filter (fun e => decide (fails G d e))).toFinset =
          B ∪ ((e :: σ).filter (fun e => decide (fails G d e))).toFinset := by
        ext x; simp [he]
      rw [ih _ (by rw [heq]; exact hB), heq]
    · have hstep : bufferStep G s d (some B) e = some B := by simp [bufferStep, he]
      rw [hstep]
      have heq : (((e :: σ).filter (fun e => decide (fails G d e)))) = σ.filter (fun e => decide (fails G d e)) := by
        simp [he]
      rw [heq] at hB ⊢
      exact ih B hB
theorem xa_roundAt_last {n : ℕ} (l : List (Round n)) (t : Round n) :
    roundAt (l ++ [t]) (l ++ [t]).length = t := by
  simp [roundAt]
theorem xa_count_eq {n : ℕ} (G : WeightedGraph n) (d : Fin n → ℝ) :
    (G.edges.toList.map (fun e => if fails G d e then 1 else 0)).sum = (violators G d).card := by
  rw [Finset.sum_map_toList, violators, Finset.card_filter]
theorem xa_W_eq {n : ℕ} (G : WeightedGraph n) (a : State n) (d : Fin n → ℝ) :
    (G.edges.toList.map (fun e => if fails G d e then edgeWeight G a e else 0)).sum =
      violatingWeight G a d := by
  rw [Finset.sum_map_toList, violatingWeight, violators, Finset.sum_filter]
theorem xa_filter_eq {n : ℕ} (G : WeightedGraph n) (d : Fin n → ℝ) :
    (G.edges.toList.filter (fun e => decide (fails G d e))).toFinset = violators G d := by
  ext x; simp [violators]
theorem xa_profile_congr {n : ℕ} (l : List (Round n)) (t t' : Round n) (h : t.d = t'.d) :
    profile (l ++ [t]) = profile (l ++ [t']) := by
  funext j x; simp [profile, h]
theorem xa_kappa_le {n : ℕ} (G : WeightedGraph n) (ts : List (Round n)) (S : Finset ℕ) (ε : ℝ) :
    kappa G ts S ≤ ε ↔ 0 ≤ ε ∧ ∀ e ∈ G.edges, (∑ j ∈ S, jump G (profile ts j) e) / S.card ≤ ε := by
  unfold kappa
  simp only [Finset.max'_le_iff, Finset.mem_insert, Finset.mem_image, forall_eq_or_imp]
  constructor
  · rintro ⟨h0, h⟩; exact ⟨h0, fun e he => h _ ⟨e, he, rfl⟩⟩
  · rintro ⟨h0, h⟩; exact ⟨h0, by rintro _ ⟨e, he, rfl⟩; exact h e he⟩
theorem xa_stop_iff {n : ℕ} (G : WeightedGraph n) (s : ℝ) (a : State n) (ts : List (Round n))
    (ε : ℝ) :
    (∃ L : Fin ts.length, (scanFlags G s a ts G.edges.toList).maxima L ≤ ε) ↔
      ∃ S ∈ suffixes ts.length, kappa G ts S ≤ ε := by
  unfold scanFlags
  simp only [xa_fold_max, xa_kappa_le, Finset.mem_toList]
  constructor
  · rintro ⟨L, h0, h⟩
    refine ⟨Finset.Icc (ts.length - (L.val + 1) + 1) ts.length, ?_, h0, ?_⟩
    · simp only [suffixes, Finset.mem_image, Finset.mem_Icc]
      exact ⟨L.val + 1, ⟨by omega, by have := L.isLt; omega⟩, rfl⟩
    · intro e he
      have hc : (Finset.Icc (ts.length - (L.val + 1) + 1) ts.length).card = L.val + 1 := by
        simp; have := L.isLt; omega
      rw [hc]; exact h e he
  · rintro ⟨S, hS, h0, h⟩
    simp only [suffixes, Finset.mem_image, Finset.mem_Icc] at hS
    obtain ⟨L, ⟨h1, h2⟩, rfl⟩ := hS
    refine ⟨⟨L - 1, by omega⟩, h0, ?_⟩
    intro e he
    have hc : (Finset.Icc (ts.length - L + 1) ts.length).card = L := by simp; omega
    have := h e he
    rw [hc] at this
    have hL : L - 1 + 1 = L := by omega
    simp only [hL]; exact this
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (a : State n) (F : Finset (Edge n)) :
    let K := roundGraph G H a F
    let d := localProfile G K s₀
    let B := violators G d
    let W := violatingWeight G a d
    let r := a.rounds.length + 1
    ∃ t : Round n,
      advance G H s₀ k ε a F = ⟨a.rounds ++ [t], (1 + t.c) * a.Q,
        if t.bulk then budget n k ε - B.card else budget n k ε⟩ ∧
      t.sample = F ∩ G.edges ∧ t.d = d ∧ t.tree = shortestTree G K s₀ ∧
      (t.bulk = true ↔ (B.card : ℝ) ≤ budget n k ε / 2) ∧
      t.bulkPins = (if t.bulk then B else ∅) ∧
      t.mu = (if t.bulk then 1 else multiplier n k r ε (W / a.Q)) ∧
      t.c = (if t.bulk then 0 else (t.mu - 1) * (W / a.Q)) ∧
      (t.stopping = true ↔ (W = 0 ∨ ∃ S ∈ suffixes r, kappa G (a.rounds ++ [t]) S ≤ ε)) := by
  intro K d B W r
  obtain ⟨proto, hproto⟩ : ∃ p : Round n, p = ⟨F ∩ G.edges, d, shortestTree G K s₀, ∅, 1, 0, false, false⟩ :=
    ⟨_, rfl⟩
  obtain ⟨flags, hflags⟩ : ∃ f : FlagState n (a.rounds ++ [proto]).length,
      f = scanFlags G (budget n k ε) a (a.rounds ++ [proto]) G.edges.toList := ⟨_, rfl⟩
  have hd : (roundAt (a.rounds ++ [proto]) (a.rounds ++ [proto]).length).d = d := by
    rw [xa_roundAt_last, hproto]
  have hcount : flags.count = B.card := by
    rw [hflags]; unfold scanFlags; rw [xa_fold_count, hd]; simp only [zero_add]; exact xa_count_eq G d
  have hW : flags.W = W := by
    rw [hflags]; unfold scanFlags; rw [xa_fold_W, hd]; simp only [zero_add]; exact xa_W_eq G a d
  have hbuf : (B.card : ℝ) ≤ budget n k ε / 2 → flags.buf = some B := by
    intro hB
    rw [hflags]; unfold scanFlags; rw [xa_fold_buf, hd]
    have := xa_buf_all G (budget n k ε) d G.edges.toList ∅ (by
      rw [Finset.empty_union, xa_filter_eq]; exact hB)
    rw [this, Finset.empty_union, xa_filter_eq]
  obtain ⟨T, hT⟩ : ∃ T : Round n, T = { proto with
      mu := if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then 1
        else multiplier n k (a.rounds.length + 1) ε (flags.W / a.Q),
      c := if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then 0
        else ((if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then 1
          else multiplier n k (a.rounds.length + 1) ε (flags.W / a.Q)) - 1) * (flags.W / a.Q),
      bulk := decide ((flags.count : ℝ) ≤ budget n k ε / 2),
      stopping := decide (flags.W = 0 ∨ ∃ L : Fin (a.rounds ++ [proto]).length, flags.maxima L ≤ ε),
      bulkPins := if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then flags.buf.getD ∅ else ∅ } :=
    ⟨_, rfl⟩
  have hadv : advance G H s₀ k ε a F = ⟨a.rounds ++ [T], (1 + T.c) * a.Q,
      if T.bulk then budget n k ε - flags.count else budget n k ε⟩ := by
    rw [hT, hflags, hproto]; rfl
  have hTd : T.d = d := by rw [hT]; show proto.d = d; rw [hproto]
  have hf : T.bulk = decide ((flags.count : ℝ) ≤ budget n k ε / 2) ∧
      T.mu = (if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then 1
        else multiplier n k (a.rounds.length + 1) ε (flags.W / a.Q)) ∧
      T.c = (if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then 0
        else ((if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then 1
          else multiplier n k (a.rounds.length + 1) ε (flags.W / a.Q)) - 1) * (flags.W / a.Q)) ∧
      T.stopping = decide (flags.W = 0 ∨ ∃ L : Fin (a.rounds ++ [proto]).length, flags.maxima L ≤ ε) ∧
      T.bulkPins = (if decide ((flags.count : ℝ) ≤ budget n k ε / 2) then flags.buf.getD ∅ else ∅) := by
    subst hT; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hfb, hfmu, hfc, hfs, hfp⟩ := hf
  have hbulk : T.bulk = true ↔ (B.card : ℝ) ≤ budget n k ε / 2 := by
    rw [hfb, hcount]; simp
  refine ⟨T, ?_, ?_, hTd, ?_, hbulk, ?_, ?_, ?_, ?_⟩
  · rw [hadv, hcount]
  · rw [hT]; show proto.sample = _; rw [hproto]
  · rw [hT]; show proto.tree = _; rw [hproto]
  · rw [hfp, hfb]
    by_cases hb : (B.card : ℝ) ≤ budget n k ε / 2
    · have hb' : (flags.count : ℝ) ≤ budget n k ε / 2 := by rw [hcount]; exact hb
      simp only [hb', decide_true, if_true]; rw [hbuf hb]; rfl
    · have hb' : ¬ (flags.count : ℝ) ≤ budget n k ε / 2 := by rw [hcount]; exact hb
      simp only [hb', decide_false]; rfl
  · rw [hfmu, hfb, hW]
  · rw [hfc, hfmu, hfb, hW]
  · have hps : profile (a.rounds ++ [T]) = profile (a.rounds ++ [proto]) :=
      xa_profile_congr _ _ _ (by rw [hTd, hproto])
    have hks : ∀ S, kappa G (a.rounds ++ [T]) S = kappa G (a.rounds ++ [proto]) S := by
      intro S; simp only [kappa, hps]
    have hlen : (a.rounds ++ [proto]).length = r := by simp [r]
    have hst := xa_stop_iff G (budget n k ε) a (a.rounds ++ [proto]) ε
    rw [← hflags] at hst
    simp only [hks]
    rw [hfs, decide_eq_true_iff, hst, hW, hlen]
