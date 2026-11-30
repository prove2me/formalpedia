-- Prove2me | solution 1 for PaceSSSP517.Certified.deterministic_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:52:00.384743+00:00
-- url     : https://prove2.me/submissions/bcba4d23-9e43-4591-b784-0d6290d18fcc

import Theorems.hex_ed.hex_5b.Thm_PaceSSSP517_Certified_failure_bound
import Theorems.hex_88.hex_0e.Thm_PaceSSSP517_Certified_certificates
import Theorems.hex_be.hex_37.Thm_PaceSSSP517_Certified_local_exact
import Theorems.hex_cb.hex_6c.Thm_PaceSSSP517_Certified_advance_spec
import Theorems.hex_14.hex_56.Thm_PaceSSSP517_Certified_traj_structure2
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem dc_edist_mono {n : ℕ} (G : WeightedGraph n) {K K' : Finset (Edge n)} (h : K ⊆ K')
    (u v : Fin n) : edistance G K' u v ≤ edistance G K u v := by
  unfold edistance
  refine le_iInf fun p => le_iInf fun hp => ?_
  refine iInf_le_of_le p (iInf_le_of_le ?_ le_rfl)
  exact ⟨hp.1, hp.2.1, hp.2.2.imp (fun a b hab => h hab)⟩
theorem dc_edist_edge {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (e : Edge n)
    (he : e ∈ K) (hlt : e.1 < e.2) :
    edistance G K e.1 e.2 ≤ ENNReal.ofReal (G.weight e) := by
  have hed : edge e.1 e.2 = e := by
    unfold edge; rw [if_pos hlt.le]
  unfold edistance
  refine iInf_le_of_le [e.1, e.2] (iInf_le_of_le ?_ ?_)
  · refine ⟨rfl, rfl, ?_⟩
    rw [List.isChain_pair]; unfold Adj; rw [hed]; exact he
  · unfold pathCost; simp [hed]
theorem dc_dist_edge {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (e : Edge n)
    (he : e ∈ K) (hlt : e.1 < e.2) (hw : 0 ≤ G.weight e) :
    distance G K e.1 e.2 ≤ G.weight e := by
  unfold distance
  have := dc_edist_edge G K e he hlt
  calc (edistance G K e.1 e.2).toReal ≤ (ENNReal.ofReal (G.weight e)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    _ = G.weight e := ENNReal.toReal_ofReal hw
theorem dc_profile_eq {n : ℕ} (ts : List (Round n)) (i : ℕ) (hi : i < ts.length) :
    profile ts (i + 1) = ts[i].d := by
  unfold profile
  funext x
  simp [List.getD_eq_getElem?_getD, hi]
theorem dc_roundAt_eq {n : ℕ} (ts : List (Round n)) (i : ℕ) (hi : i < ts.length) :
    roundAt ts (i + 1) = ts[i] := by
  unfold roundAt
  simp [List.getD_eq_getElem?_getD, hi]
theorem dc_exec_all {n : ℕ} (ts : List (Round n)) (h : ∀ t ∈ ts, t.stopping = false) :
    execution ts = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold execution
    rw [if_neg (by simp [h t (by simp)]), ih (fun t' ht' => h t' (by simp [ht']))]
theorem dc_exec_take {n : ℕ} (ts : List (Round n)) (j : ℕ) (hj : j < ts.length)
    (hpre : ∀ i (hi : i < j), (ts[i]'(by omega)).stopping = false)
    (hstop : ts[j].stopping = true) : execution ts = ts.take (j + 1) := by
  induction ts generalizing j with
  | nil => simp at hj
  | cons t ts ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hstop
      unfold execution; rw [if_pos hstop]; simp
    | succ j =>
      have h0 := hpre 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      unfold execution; rw [if_neg (by simp [h0])]
      rw [ih j (by simpa using hj) (fun i hi => by simpa using hpre (i+1) (by omega))
        (by simpa using hstop)]
      simp
theorem dc_sum_profile {n : ℕ} (g : (Fin n → ℝ) → ℝ) (ts : List (Round n)) :
    ∑ j ∈ Finset.Icc 1 ts.length, g (profile ts j) = (ts.map (fun t => g t.d)).sum := by
  induction ts using List.reverseRecOn with
  | nil => simp
  | append_singleton ts t ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_Icc_succ_top (by omega)]
    rw [List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : ∀ j ∈ Finset.Icc 1 ts.length, profile (ts ++ [t]) j = profile ts j := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [dc_profile_eq _ i (by simp; omega), dc_profile_eq _ i (by omega)]
      rw [List.getElem_append_left]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h1 j hj]), ih]
    rw [dc_profile_eq _ ts.length (by simp)]
    simp
theorem dc_list_sum_le {α : Type*} (ts : List α) (f : α → ℕ) (c : ℝ)
    (h : ∀ t ∈ ts, (f t : ℝ) ≤ c) : (((ts.map f).sum : ℕ) : ℝ) ≤ ts.length * c := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_succ]
    have := h t (by simp)
    have := ih (fun t' ht' => h t' (by simp [ht']))
    linarith
theorem dc_list_disj_card {α β : Type*} [DecidableEq β] (ts : List α) (S : α → Finset β)
    (U : Finset β) (hsub : ∀ t ∈ ts, S t ⊆ U)
    (hdisj : ts.Pairwise (fun t t' => Disjoint (S t) (S t'))) :
    (ts.map (fun t => (S t).card)).sum ≤ U.card := by
  have key : ∀ ts : List α, ts.Pairwise (fun t t' => Disjoint (S t) (S t')) →
      (ts.map (fun t => (S t).card)).sum = (ts.foldr (fun t acc => S t ∪ acc) ∅).card ∧
      ∀ x ∈ ts.foldr (fun t acc => S t ∪ acc) ∅, ∃ t ∈ ts, x ∈ S t := by
    intro ts hp
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.pairwise_cons] at hp
      obtain ⟨ih1, ih2⟩ := ih hp.2
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, List.foldr_cons]
        rw [Finset.card_union_of_disjoint, ih1]
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨t', ht', hxt'⟩ := ih2 x hx'
        exact Finset.disjoint_left.1 (hp.1 t' ht') hx hxt'
      · intro x hx
        simp only [List.foldr_cons, Finset.mem_union] at hx
        rcases hx with hx | hx
        · exact ⟨t, by simp, hx⟩
        · obtain ⟨t', ht', hxt'⟩ := ih2 x hx
          exact ⟨t', by simp [ht'], hxt'⟩
  obtain ⟨h1, h2⟩ := key ts hdisj
  rw [h1]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨t, ht, hxt⟩ := h2 x hx
  exact hsub t ht hxt
theorem dc_round_facts {n k : ℕ} {ε : ℝ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (hHE : H ⊆ G.edges) (hHc : Connected H) (Fs : List (Finset (Edge n))) (i : ℕ) (t : Round n)
    (ht : (trajectory G H s₀ k ε Fs).rounds[i]? = some t) :
    let a := trajectory G H s₀ k ε (Fs.take i)
    let F := Fs.getD i ∅
    let K := roundGraph G H a F
    i < Fs.length ∧ H ⊆ K ∧ K ⊆ G.edges ∧ t.d = localProfile G K s₀ ∧
    t.tree = shortestTree G K s₀ ∧ t.sample = F ∩ G.edges ∧
    (t.bulk = true ↔ ((violators G t.d).card : ℝ) ≤ budget n k ε / 2) ∧
    t.bulkPins = (if t.bulk then violators G t.d else ∅) ∧
    (t.stopping = true ↔ (violatingWeight G a t.d = 0 ∨
      ∃ S ∈ suffixes (i + 1), kappa G ((trajectory G H s₀ k ε Fs).rounds.take (i + 1)) S ≤ ε)) ∧
    (trajectory G H s₀ k ε (Fs.take (i + 1))).rounds =
      (trajectory G H s₀ k ε Fs).rounds.take (i + 1) ∧
    a.rounds = (trajectory G H s₀ k ε Fs).rounds.take i := by
  intro a F K
  have hts := traj_structure2 G H s₀ k ε Fs
  dsimp only at hts
  obtain ⟨hlen, htake, hstep, -, -, -, -, -, -, -, -⟩ := hts
  have hi : i < Fs.length := by
    have := (List.getElem?_eq_some_iff.1 ht).1; omega
  have hpinE := (traj_structure2 G H s₀ k ε (Fs.take i)).2.2.2.2.2.1 hHE hHc
  have hKE : K ⊆ G.edges := by
    intro e he
    simp only [K, roundGraph, Finset.mem_union, Finset.mem_inter] at he
    rcases he with (he | he) | he
    · exact hHE he
    · exact hpinE he
    · exact he.2
  have hHK : H ⊆ K := fun e he => by
    simp only [K, roundGraph, Finset.mem_union]; exact Or.inl (Or.inl he)
  have has := advance_spec G H s₀ k ε a F
  dsimp only at has
  obtain ⟨t', heq, hsample, hd, htree, hbulk, hpins, -, -, hstop⟩ := has
  have h1 : (trajectory G H s₀ k ε (Fs.take (i + 1))).rounds =
      (trajectory G H s₀ k ε Fs).rounds.take (i + 1) := htake (i + 1) (by omega)
  have h2 : a.rounds = (trajectory G H s₀ k ε Fs).rounds.take i := htake i (by omega)
  have h3 : trajectory G H s₀ k ε (Fs.take (i + 1)) = advance G H s₀ k ε a F := hstep i hi
  rw [h3, heq] at h1
  simp only at h1
  rw [List.take_add_one, ht, h2] at h1
  simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true] at h1
  subst h1
  have halen : a.rounds.length = i := by rw [h2, List.length_take]; omega
  refine ⟨hi, hHK, hKE, hd, htree, hsample, hbulk.trans (by rw [hd]), by rw [hpins, hd], ?_, ?_, h2⟩
  · rw [hstop, hd]
    constructor
    · rintro (h | ⟨S, hS, hk⟩)
      · exact Or.inl h
      · refine Or.inr ⟨S, ?_, ?_⟩
        · rwa [halen] at hS
        · rw [List.take_add_one, ht, ← h2]; simpa using hk
    · rintro (h | ⟨S, hS, hk⟩)
      · exact Or.inl h
      · refine Or.inr ⟨S, ?_, ?_⟩
        · rwa [halen]
        · rw [List.take_add_one, ht, ← h2] at hk; simpa using hk
  · rw [h3, heq]; simp only; rw [List.take_add_one, ht, h2]; simp
theorem dc_conn_mono {n : ℕ} {K K' : Finset (Edge n)} (h : K ⊆ K') (hc : Connected K) :
    Connected K' := by
  intro u v
  obtain ⟨p, hp⟩ := hc u v
  exact ⟨p, hp.1, hp.2.1, hp.2.2.imp (fun a b hab => h hab)⟩
theorem dc_dist_symm {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) (u v : Fin n) :
    distance G K u v = distance G K v u := by
  unfold distance; rw [((local_exact G K s₀ hK hc).1 u v).2.1]
theorem dc_abs_le {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) (u v : Fin n) :
    |localProfile G K s₀ u - localProfile G K s₀ v| ≤ distance G K u v := by
  have h := (local_exact G K s₀ hK hc).2.2.2.1
  have h1 := h u v
  have h2 := h v u
  rw [dc_dist_symm G K s₀ hK hc v u] at h2
  rw [abs_le]; constructor <;> linarith
theorem dc_K_nofail {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n)
    (hK : K ⊆ G.edges) (hc : Connected K) (e : Edge n) (he : e ∈ K) :
    ¬ fails G (localProfile G K s₀) e := by
  unfold fails; push Not
  exact (dc_abs_le G K s₀ hK hc e.1 e.2).trans
    (dc_dist_edge G K e he (G.ordered e (hK he)) (G.positive e (hK he)).le)
theorem dc_jump_zero {n : ℕ} (G : WeightedGraph n) (d : Fin n → ℝ) (e : Edge n)
    (h : ¬ fails G d e) : jump G d e = 0 := by
  unfold fails at h; push Not at h
  unfold jump; rw [max_eq_right (by linarith), zero_div]
theorem dc_jump_nonneg {n : ℕ} (G : WeightedGraph n) (d : Fin n → ℝ) (e : Edge n)
    (he : e ∈ G.edges) : 0 ≤ jump G d e := by
  unfold jump; exact div_nonneg (le_max_right _ _) (G.positive e he).le
theorem dc_jump_le {n k : ℕ} {ε : ℝ} (G : WeightedGraph n) (H K : Finset (Edge n)) (s₀ : Fin n)
    (hk : 2 ≤ k) (hε : ε < 1) (hε0 : 0 < ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε)) (hHK : H ⊆ K) (hKE : K ⊆ G.edges)
    (e : Edge n) (he : e ∈ G.edges) :
    jump G (localProfile G K s₀) e ≤ 2 * k - 1 := by
  have hHE : H ⊆ G.edges := hH.1
  have hHc : Connected H := hH.2.1
  have hKc : Connected K := dc_conn_mono hHK hHc
  set α : ℝ := 2 * (k : ℝ) - 1 + ε with hα
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hα1 : 1 ≤ α := by rw [hα]; linarith
  have hw := G.positive e he
  have hKH : distance G K e.1 e.2 ≤ distance G H e.1 e.2 := by
    unfold distance
    exact ENNReal.toReal_mono ((local_exact G H s₀ hHE hHc).1 e.1 e.2).1
      (dc_edist_mono G hHK e.1 e.2)
  have hHG : distance G H e.1 e.2 ≤ α * distance G G.edges e.1 e.2 := by
    unfold distance
    have hfin := ((local_exact G G.edges s₀ (subset_refl _) hG).1 e.1 e.2).1
    have := hH.2.2 e.1 e.2
    calc (edistance G H e.1 e.2).toReal
        ≤ (ENNReal.ofReal α * edistance G G.edges e.1 e.2).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) this
      _ = α * (edistance G G.edges e.1 e.2).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  have hGw : distance G G.edges e.1 e.2 ≤ G.weight e :=
    dc_dist_edge G G.edges e he (G.ordered e he) hw.le
  have habs := dc_abs_le G K s₀ hKE hKc e.1 e.2
  have hΔ : |localProfile G K s₀ e.1 - localProfile G K s₀ e.2| ≤ α * G.weight e := by
    calc _ ≤ distance G K e.1 e.2 := habs
      _ ≤ distance G H e.1 e.2 := hKH
      _ ≤ α * distance G G.edges e.1 e.2 := hHG
      _ ≤ α * G.weight e := mul_le_mul_of_nonneg_left hGw (by linarith)
  unfold jump
  rw [div_le_iff₀ hw]
  have : max (|localProfile G K s₀ e.1 - localProfile G K s₀ e.2| - G.weight e) 0 ≤
      (α - 1) * G.weight e := by
    apply max_le
    · nlinarith
    · exact mul_nonneg (by linarith) hw.le
  calc _ ≤ (α - 1) * G.weight e := this
    _ ≤ (2 * k - 1) * G.weight e := by
      apply mul_le_mul_of_nonneg_right _ hw.le; rw [hα]; linarith
theorem dc_list_fail_sum {α : Type*} (ts : List α) (f : α → ℝ) (p : α → Bool) (c : ℝ)
    (h : ∀ t ∈ ts, f t ≤ if p t then c else 0) :
    (ts.map f).sum ≤ (ts.filter p).length * c := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ih' := ih (fun t' ht' => h t' (by simp [ht']))
    have ht := h t (by simp)
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hp : p t = true
    · simp only [hp, if_true] at ht ⊢
      simp only [List.length_cons, Nat.cast_succ]; linarith
    · simp only [hp, if_false, Bool.false_eq_true] at ht ⊢
      linarith
theorem dc_st_take {n k : ℕ} {ε : ℝ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs) (m : ℕ) :
    SampleTrace G H s₀ k ε (Fs.take m) := by
  intro i hi
  rw [List.length_take] at hi
  have h1 : (Fs.take m).take i = Fs.take i := by
    rw [List.take_take]; congr 1; omega
  have h2 : (Fs.take m).getD i ∅ = Fs.getD i ∅ := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos (by omega)]
  have := hFs i (by omega)
  dsimp only at this ⊢
  rw [h1, h2]; exact this
theorem dc_mem_take {α : Type*} (rs : List α) (j : ℕ) (t : α) (ht : t ∈ rs.take j) :
    ∃ i, i < j ∧ rs[i]? = some t := by
  obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.1 ht
  rw [List.length_take] at hi
  refine ⟨i, by omega, ?_⟩
  rw [List.getElem?_eq_some_iff]
  refine ⟨by omega, ?_⟩
  rw [← hti, List.getElem_take]
theorem dc_budget_pos {n k : ℕ} {ε : ℝ} (hp : Parameters n k ε) : 0 < budget n k ε := by
  obtain ⟨hk, hε0, hε1, hlog, -⟩ := hp
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < Real.log n := by linarith
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hl
    · exact_mod_cast h
  unfold budget
  have := Real.rpow_pos_of_pos hn (1 + 1 / (k : ℝ))
  positivity
theorem dc_stop_exists (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hlen : Fs.length = roundCap k ε)
    (hgood : ∀ i < Fs.length,
      (∀ t ∈ (trajectory G H s₀ k ε (Fs.take i)).rounds, t.stopping = false) →
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
          (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q ∧
      (((Fs.getD i ∅) ∩ G.edges).card : ℝ) ≤ 2 * budget n k ε) :
    ∃ (j : ℕ) (t : Round n), (trajectory G H s₀ k ε Fs).rounds[j]? = some t ∧ t.stopping = true := by
  obtain ⟨hk, hε0, hε1, hlog, h12⟩ := hparams
  have hparams : Parameters n k ε := ⟨hk, hε0, hε1, hlog, h12⟩
  set rs := (trajectory G H s₀ k ε Fs).rounds with hrs
  have hts := traj_structure2 G H s₀ k ε Fs
  dsimp only at hts
  obtain ⟨hrlen, htake, -, -, -, -, -, -, -, -, -⟩ := hts
  by_contra hcon
  push Not at hcon
  have hns : ∀ (j : ℕ) (t : Round n), rs[j]? = some t → t.stopping = false := by
    intro j t ht; have := hcon j t ht; simpa using this
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set N := Fs.length with hN
  have hNpos : 1 ≤ N := by
    rw [hlen]; unfold roundCap
    apply Nat.one_le_iff_ne_zero.2
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    have : 0 < 11 * (k : ℝ) ^ 2 / ε := by positivity
    linarith
  have hfb := failure_bound n k ε G H s₀ hparams hG hH Fs hFs hNpos (by rw [← hN]; exact hlen.le)
    (by
      intro t ht
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.dropLast_subset _ ht)
      exact hns j t hj)
    (by
      intro i hi
      refine (hgood i (by omega) ?_).1
      intro t ht
      rw [htake i (by omega)] at ht
      obtain ⟨j, -, hj⟩ := dc_mem_take rs i t ht
      exact hns j t hj)
  have hrsl : rs.length = N := hrlen
  obtain ⟨t, ht⟩ : ∃ t, rs[N - 1]? = some t :=
    ⟨rs[N - 1]'(by omega), List.getElem?_eq_getElem _⟩
  have hrf := dc_round_facts G H s₀ hH.1 hH.2.1 Fs (N - 1) t ht
  dsimp only at hrf
  obtain ⟨-, hHK, hKE, hd, -, -, -, -, hstop, -, -⟩ := hrf
  have hsub : N - 1 + 1 = N := by omega
  rw [hsub, List.take_of_length_le hrlen.le, ← hrs] at hstop
  rw [← hrs] at hfb
  have : t.stopping = true := by
    rw [hstop]
    refine Or.inr ⟨Finset.Icc 1 N, ?_, ?_⟩
    · unfold suffixes
      rw [Finset.mem_image]
      exact ⟨N, Finset.mem_Icc.2 ⟨hNpos, le_rfl⟩, by rw [Nat.sub_self]⟩
    · unfold kappa
      apply Finset.max'_le
      intro y hy
      rw [Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | ⟨e, he, rfl⟩
      · exact hε0.le
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hNr : rs.length = N := hrlen
      have hsum := dc_sum_profile (fun d => jump G d e) rs
      rw [hNr] at hsum
      rw [hsum]
      have hfail := hfb e he
      have hbound : (rs.map (fun t => jump G t.d e)).sum ≤
          (failureCount G rs e : ℝ) * (2 * k - 1) := by
        unfold failureCount
        apply dc_list_fail_sum
        intro t' ht'
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht'
        have hrf' := dc_round_facts G H s₀ hH.1 hH.2.1 Fs j t' hj
        dsimp only at hrf'
        obtain ⟨-, hHK', hKE', hd', -⟩ := hrf'
        by_cases hf : fails G t'.d e
        · simp only [hf, decide_true, if_true]
          rw [hd']; exact dc_jump_le G H _ s₀ hk hε1 hε0 hG hH hHK' hKE' e he
        · simp only [hf, decide_false, Bool.false_eq_true, if_false]
          rw [dc_jump_zero G _ e hf]
      have hNε : 11 * (k : ℝ) ^ 2 ≤ ε * N := by
        have := Nat.le_ceil (11 * (k : ℝ) ^ 2 / ε)
        have hc : (N : ℝ) = (⌈11 * (k : ℝ) ^ 2 / ε⌉₊ : ℕ) := by rw [hlen]; rfl
        rw [hc]
        rw [div_le_iff₀ hε0] at this; linarith
      have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
      rw [div_le_iff₀ hNpos']
      have hfc0 : (0 : ℝ) ≤ failureCount G rs e := Nat.cast_nonneg _
      calc _ ≤ (failureCount G rs e : ℝ) * (2 * k - 1) := hbound
        _ ≤ (53 / 10 * k + 1) * (2 * k - 1) :=
          mul_le_mul_of_nonneg_right hfail (by linarith)
        _ ≤ 11 * (k : ℝ) ^ 2 := by nlinarith
        _ ≤ ε * N := hNε
  rw [hns _ _ ht] at this
  exact Bool.false_ne_true this
theorem dc_stored_sub {n : ℕ} (G : WeightedGraph n) (t : Round n) :
    storedViolators G t ⊆ t.bulkPins := by
  unfold storedViolators; split_ifs <;> simp
theorem dc_tree_card {n : ℕ} (G : WeightedGraph n) (K : Finset (Edge n)) (s₀ : Fin n) :
    (shortestTree G K s₀).card + 1 ≤ n := by
  unfold shortestTree
  have h1 := Finset.card_image_le (s := Finset.univ.erase s₀)
    (f := fun v => edge (parent G K s₀ v) v)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  have := s₀.pos
  omega
theorem dc_main (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hlen : Fs.length = roundCap k ε)
    (hgood : ∀ i < Fs.length,
      (∀ t ∈ (trajectory G H s₀ k ε (Fs.take i)).rounds, t.stopping = false) →
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
          (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q ∧
      (((Fs.getD i ∅) ∩ G.edges).card : ℝ) ≤ 2 * budget n k ε) :
    let ts := execution (trajectory G H s₀ k ε Fs).rounds
    (∀ e ∈ G.edges, failureCount G ts e ≤ 6 * k) ∧
    1 ≤ ts.length ∧ ts.length ≤ roundCap k ε ∧ stopped ts ∧
    (∃ t, ts.getLast? = some t ∧
      t.tree ⊆ G.edges ∧ Connected t.tree ∧ t.tree.card + 1 = n ∧
      ∀ x, edistance G G.edges s₀ x ≠ ⊤ ∧
        (∃ p, IsWalk G.edges s₀ x p ∧ pathCost G p = distance G G.edges s₀ x) ∧
        distance G G.edges s₀ x ≤ t.d x ∧
        t.d x ≤ (1 + ε) * distance G G.edges s₀ x ∧
        edistance G t.tree s₀ x = ENNReal.ofReal (t.d x)) ∧
    Vcount G ts ≤ G.edges.card ∧ (Vcount G ts : ℝ) ≤ ts.length * budget n k ε / 2 ∧
    (∀ t ∈ ts, (t.sample.card : ℝ) ≤ 2 * budget n k ε ∧ t.tree.card + 1 ≤ n) := by
  intro ts
  have hparams' := hparams
  obtain ⟨hk, hε0, hε1, hlog, h12⟩ := hparams'
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hex := dc_stop_exists n k ε G H s₀ hparams hG hH Fs hFs hlen hgood
  set rs := (trajectory G H s₀ k ε Fs).rounds with hrs
  have hts := traj_structure2 G H s₀ k ε Fs
  dsimp only at hts
  obtain ⟨hrlen, htake, hstep, hpinstep, hpinmono, -, -, -, -, -, -⟩ := hts
  rw [← hrs] at hrlen htake hpinstep
  classical
  let P : ℕ → Prop := fun j => ∃ t : Round n, rs[j]? = some t ∧ t.stopping = true
  have hexP : ∃ j, P j := hex
  set j := Nat.find hexP with hjdef
  obtain ⟨t, ht, htstop⟩ := Nat.find_spec hexP
  rw [← hjdef] at ht
  have hmin : ∀ i < j, ∀ t' : Round n, rs[i]? = some t' → t'.stopping = false := by
    intro i hi t' ht'
    have := Nat.find_min hexP hi
    simp only [P, not_exists, not_and] at this
    simpa using this t' ht'
  have hj : j < rs.length := (List.getElem?_eq_some_iff.1 ht).1
  have hjF : j < Fs.length := by omega
  have hrsj : rs[j] = t := (List.getElem?_eq_some_iff.1 ht).2
  have hexec : ts = rs.take (j + 1) := by
    show execution rs = rs.take (j + 1)
    apply dc_exec_take rs j hj
    · intro i hi; exact hmin i hi _ (List.getElem?_eq_getElem _)
    · rw [hrsj]; exact htstop
  have htsj : ts = rs.take j ++ [t] := by
    rw [hexec, List.take_add_one, ht]; rfl
  have htslen : ts.length = j + 1 := by rw [htsj]; simp; omega
  have hpre_ns : ∀ i ≤ j, ∀ t' ∈ (trajectory G H s₀ k ε (Fs.take i)).rounds,
      t'.stopping = false := by
    intro i hi t' ht'
    rw [htake i (by omega)] at ht'
    obtain ⟨i', hi', hi''⟩ := dc_mem_take rs i t' ht'
    exact hmin i' (by omega) t' hi''
  have hmem_ts : ∀ t' ∈ ts, ∃ i, i ≤ j ∧ rs[i]? = some t' := by
    intro t' ht'
    rw [hexec] at ht'
    obtain ⟨i, hi, hi'⟩ := dc_mem_take rs (j + 1) t' ht'
    exact ⟨i, by omega, hi'⟩
  have hBpos := dc_budget_pos hparams
  have hts_r : (trajectory G H s₀ k ε (Fs.take (j + 1))).rounds = ts := by
    rw [htake (j + 1) (by omega), hexec]
  have hFlen : (Fs.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
  have hfb := failure_bound n k ε G H s₀ hparams hG hH (Fs.take (j + 1))
    (dc_st_take G H s₀ Fs hFs (j + 1)) (by omega) (by rw [hFlen, ← hlen]; omega)
    (by
      intro t' ht'
      rw [hts_r, htsj, List.dropLast_concat] at ht'
      obtain ⟨i, hi, hi'⟩ := dc_mem_take rs j t' ht'
      exact hmin i hi t' hi')
    (by
      intro i hi
      rw [hFlen] at hi
      have h1 : (Fs.take (j + 1)).take i = Fs.take i := by
        rw [List.take_take]; congr 1; omega
      have h2 : (Fs.take (j + 1)).getD i ∅ = Fs.getD i ∅ := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
          if_pos (by omega)]
      rw [h1, h2]
      exact (hgood i (by omega) (hpre_ns i (by omega))).1)
  rw [hts_r] at hfb
  have hrf := dc_round_facts G H s₀ hH.1 hH.2.1 Fs j t ht
  dsimp only at hrf
  obtain ⟨-, hHK, hKE, hd, htree, -, -, -, hstopiff, hround1, hround0⟩ := hrf
  rw [← hrs] at hstopiff hround1 hround0
  have hKc := dc_conn_mono hHK hH.2.1
  obtain ⟨hall, hprof, -, -, hTs, hTc, hTcard, hTd⟩ := local_exact G _ s₀ hKE hKc
  have hGall := (local_exact G G.edges s₀ (subset_refl _) hG).1
  refine ⟨?_, by omega, by rw [htslen, ← hlen]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have h1 := hfb e he
    have h2 : (failureCount G ts e : ℝ) ≤ 6 * k := by linarith
    exact_mod_cast h2
  · exact ⟨t, by rw [htsj]; simp, htstop⟩
  · refine ⟨t, by rw [htsj]; simp, by rw [htree]; exact hTs.trans hKE,
      by rw [htree]; exact hTc, by rw [htree]; exact hTcard, fun x => ?_⟩
    have hdistnn : 0 ≤ distance G G.edges s₀ x := ENNReal.toReal_nonneg
    have hlow : distance G G.edges s₀ x ≤ t.d x := by
      rw [hd, hprof x]; unfold distance
      exact ENNReal.toReal_mono (hall s₀ x).1 (dc_edist_mono G hKE s₀ x)
    refine ⟨(hGall s₀ x).1, (hGall s₀ x).2.2, hlow, ?_, ?_⟩
    · 
      have hPre : PreHistory G H s₀ k ε (trajectory G H s₀ k ε (Fs.take j)) :=
        ⟨Fs.take j, dc_st_take G H s₀ Fs hFs j, rfl, hpre_ns j le_rfl⟩
      have hF : Fs.getD j ∅ ⊆ G.edges := by
        have := hFs j hjF
        dsimp only at this
        exact this.1
      have hc := certificates n k ε G H s₀ hparams hG hH _ hPre _ hF
      dsimp only at hc
      have halen : (trajectory G H s₀ k ε (Fs.take j)).rounds.length = j := by
        rw [hround0, List.length_take]; omega
      rw [← hstep j hjF, hround1, halen] at hc
      have hra : roundAt (rs.take (j + 1)) (j + 1) = t := by
        rw [dc_roundAt_eq _ j (by rw [List.length_take]; omega), List.getElem_take, hrsj]
      rw [hra] at hc
      obtain ⟨hca, hcb⟩ := hc
      rcases hstopiff.1 htstop with hW | ⟨S, hS, hkap⟩
      · rw [(hca hW).1 x]; nlinarith
      · unfold suffixes at hS
        rw [Finset.mem_image] at hS
        obtain ⟨L, hL, rfl⟩ := hS
        rw [Finset.mem_Icc] at hL
        have hne : (Finset.Icc (j + 1 - L + 1) (j + 1)).Nonempty :=
          ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩⟩
        have hsub : Finset.Icc (j + 1 - L + 1) (j + 1) ⊆ past (j + 1) := by
          intro y hy; unfold past; rw [Finset.mem_Icc] at hy ⊢; omega
        obtain ⟨h1, h2⟩ := hcb _ hne hsub x
        calc t.d x ≤ _ := h1
          _ ≤ _ := h2
          _ ≤ (1 + ε) * distance G G.edges s₀ x :=
            mul_le_mul_of_nonneg_right (by linarith) hdistnn
    · rw [htree, hTd x, hd, hprof x]; unfold distance
      rw [ENNReal.ofReal_toReal (hall s₀ x).1]
  · 
    unfold Vcount
    apply dc_list_disj_card ts (storedViolators G) G.edges
    · intro t' ht'
      obtain ⟨i, -, hi⟩ := hmem_ts t' ht'
      have hrf' := dc_round_facts G H s₀ hH.1 hH.2.1 Fs i t' hi
      dsimp only at hrf'
      obtain ⟨-, -, -, -, -, -, -, hpins, -⟩ := hrf'
      refine (dc_stored_sub G t').trans ?_
      rw [hpins]; split_ifs
      · exact Finset.filter_subset _ _
      · exact Finset.empty_subset _
    · rw [List.pairwise_iff_getElem]
      intro i i' hi hi' hii'
      rw [htslen] at hi hi'
      have hgi : ts[i] = rs[i] := by
        simp only [hexec, List.getElem_take]
      have hgi' : ts[i'] = rs[i'] := by
        simp only [hexec, List.getElem_take]
      rw [hgi, hgi']
      rw [Finset.disjoint_left]
      intro e he he'
      have hri : rs[i]? = some rs[i] := List.getElem?_eq_getElem _
      have hri' : rs[i']? = some rs[i'] := List.getElem?_eq_getElem _
      have hrfi := dc_round_facts G H s₀ hH.1 hH.2.1 Fs i _ hri
      dsimp only at hrfi
      obtain ⟨-, -, -, -, -, -, -, hpinsi, -⟩ := hrfi
      have hrfi' := dc_round_facts G H s₀ hH.1 hH.2.1 Fs i' _ hri'
      dsimp only at hrfi'
      obtain ⟨-, -, hKE', hd', -, -, -, hpinsi', -⟩ := hrfi'
      have hKc' := dc_conn_mono (fun x hx => by
          simp only [roundGraph, Finset.mem_union]; exact Or.inl (Or.inl hx)) hH.2.1
        (K' := roundGraph G H (trajectory G H s₀ k ε (Fs.take i')) (Fs.getD i' ∅))
      have heb : e ∈ rs[i].bulkPins := dc_stored_sub G _ he
      have hpin : e ∈ pinned G (trajectory G H s₀ k ε (Fs.take (i + 1))) := by
        rw [hpinstep i (by omega), dc_roundAt_eq rs i (by omega)]
        simp [heb]
      have hpin' := hpinmono (i + 1) i' (by omega) hpin
      have hK' : e ∈ roundGraph G H (trajectory G H s₀ k ε (Fs.take i')) (Fs.getD i' ∅) := by
        simp only [roundGraph, Finset.mem_union]; exact Or.inl (Or.inr hpin')
      have hnf := dc_K_nofail G _ s₀ hKE' hKc' e hK'
      rw [← hd'] at hnf
      have heb' : e ∈ rs[i'].bulkPins := dc_stored_sub G _ he'
      rw [hpinsi'] at heb'
      split_ifs at heb'
      · unfold violators at heb'
        rw [Finset.mem_filter] at heb'
        exact hnf heb'.2
      · simp at heb'
  · 
    unfold Vcount
    have := dc_list_sum_le ts (fun t => (storedViolators G t).card) (budget n k ε / 2) (by
      intro t' ht'
      obtain ⟨i, -, hi⟩ := hmem_ts t' ht'
      have hrf' := dc_round_facts G H s₀ hH.1 hH.2.1 Fs i t' hi
      dsimp only at hrf'
      obtain ⟨-, -, -, -, -, -, hbulk, hpins, -⟩ := hrf'
      unfold storedViolators
      split_ifs with hb
      · have hb1 : t'.bulk = true := by simp at hb; exact hb.1
        rw [hpins, if_pos hb1]
        exact hbulk.1 hb1
      · simp; linarith)
    rw [mul_div_assoc]; exact this
  · intro t' ht'
    obtain ⟨i, hi, hi'⟩ := hmem_ts t' ht'
    have hrf' := dc_round_facts G H s₀ hH.1 hH.2.1 Fs i t' hi'
    dsimp only at hrf'
    obtain ⟨hiF, -, -, -, htree', hsample', -⟩ := hrf'
    refine ⟨?_, ?_⟩
    · rw [hsample']; exact (hgood i hiF (hpre_ns i hi)).2
    · rw [htree']; exact dc_tree_card G _ s₀
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (H : Finset (Edge n))
    (s₀ : Fin n)
    (hparams : Parameters n k ε) (hG : Connected G.edges)
    (hH : IsSpanner G H (2 * (k : ℝ) - 1 + ε))
    (Fs : List (Finset (Edge n))) (hFs : SampleTrace G H s₀ k ε Fs)
    (hlen : Fs.length = roundCap k ε)
    (hgood : ∀ i < Fs.length,
      (∀ t ∈ (trajectory G H s₀ k ε (Fs.take i)).rounds, t.stopping = false) →
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
          (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q ∧
      (((Fs.getD i ∅) ∩ G.edges).card : ℝ) ≤ 2 * budget n k ε) :
    let ts := execution (trajectory G H s₀ k ε Fs).rounds
    (∀ e ∈ G.edges, failureCount G ts e ≤ 6 * k) ∧
    1 ≤ ts.length ∧ ts.length ≤ roundCap k ε ∧ stopped ts ∧
    (∃ t, ts.getLast? = some t ∧
      t.tree ⊆ G.edges ∧ Connected t.tree ∧ t.tree.card + 1 = n ∧
      ∀ x, edistance G G.edges s₀ x ≠ ⊤ ∧
        (∃ p, IsWalk G.edges s₀ x p ∧ pathCost G p = distance G G.edges s₀ x) ∧
        distance G G.edges s₀ x ≤ t.d x ∧
        t.d x ≤ (1 + ε) * distance G G.edges s₀ x ∧
        edistance G t.tree s₀ x = ENNReal.ofReal (t.d x)) ∧
    Vcount G ts ≤ G.edges.card ∧ (Vcount G ts : ℝ) ≤ ts.length * budget n k ε / 2 ∧
    (∀ t ∈ ts, (t.sample.card : ℝ) ≤ 2 * budget n k ε ∧ t.tree.card + 1 ≤ n) := by
  exact dc_main n k ε G H s₀ hparams hG hH Fs hFs hlen hgood
