-- Prove2me | solution 1 for NodeStableProj.Main.lemma_3_3_projection
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:25:28.587247+00:00
-- url     : https://prove2.me/submissions/acba9a2f-e8bf-4acb-8fff-50bcfbd1eed7

import Mathlib
import Definitions.hex_9b.hex_f5.Def_NodeStableProj_Main_Stability
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection

open MeasureTheory

namespace NodeStableProj.Dev.Proj
open NodeStableProj.Main

lemma inc_count (τ : ℝ) (noise : ℕ → ℝ) (b : ℝ) (d : Detector) :
    (d.increment τ noise b).count = if d.flag then d.count else d.count + b := by
  unfold Detector.increment; split_ifs <;> simp_all

lemma inc_flag_true (τ : ℝ) (noise : ℕ → ℝ) (b : ℝ) (d : Detector) (h : d.flag = true) :
    (d.increment τ noise b).flag = true := by
  unfold Detector.increment; simp [h]

noncomputable def addB (G : Graph) (st : Alg1State) (a b : ℕ) : Bool :=
  decide (s(a, b) ∈ G.E) && !(st.det a).flag && !(st.det b).flag

lemma step_H (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) :
    (alg1Step D Dhat G ν st (a, b)).H = if addB G st a b then insert s(a, b) st.H else st.H := rfl

lemma step_bad (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) :
    (alg1Step D Dhat G ν st (a, b)).bad = (st.bad || badStep D Dhat (st.det a)
      ((st.det a).increment (((D : ℝ) + Dhat) / 2) (ν a) (if addB G st a b then 1 else 0)) ||
      badStep D Dhat (st.det b)
      ((st.det b).increment (((D : ℝ) + Dhat) / 2) (ν b) (if addB G st a b then 1 else 0))) := rfl

lemma step_det_a (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) (hab : a ≠ b) :
    (alg1Step D Dhat G ν st (a, b)).det a =
      (st.det a).increment (((D : ℝ) + Dhat) / 2) (ν a) (if addB G st a b then 1 else 0) := by
  show Function.update (Function.update st.det a _) b _ a = _
  rw [Function.update_of_ne hab, Function.update_self]; rfl

lemma step_det_b (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) :
    (alg1Step D Dhat G ν st (a, b)).det b =
      (st.det b).increment (((D : ℝ) + Dhat) / 2) (ν b) (if addB G st a b then 1 else 0) := by
  show Function.update (Function.update st.det a _) b _ b = _
  rw [Function.update_self]; rfl

lemma step_det_other (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b w : ℕ)
    (ha : w ≠ a) (hb : w ≠ b) : (alg1Step D Dhat G ν st (a, b)).det w = st.det w := by
  show Function.update (Function.update st.det a _) b _ w = _
  rw [Function.update_of_ne hb, Function.update_of_ne ha]

def Q (D Dhat : ℕ) (G : Graph) (st : Alg1State) : Prop :=
  (∀ e ∈ st.H, e ∈ G.E) ∧
  (∀ u, (st.det u).count = ((st.H.filter (fun e => u ∈ e)).card : ℝ)) ∧
  (st.bad = false → ∀ u, ((st.det u).flag = false → (st.det u).count < Dhat) ∧
      ((st.det u).flag = true → (D : ℝ) ≤ (st.det u).count) ∧ (st.det u).count ≤ Dhat)

lemma Q_init (D Dhat : ℕ) (hD : 0 < D) (hDD : D < Dhat) (G : Graph) : Q D Dhat G Alg1State.init := by
  refine ⟨by simp [Alg1State.init], by simp [Alg1State.init, Detector.init], ?_⟩
  intro _ u
  simp only [Alg1State.init, Detector.init]
  refine ⟨fun _ => ?_, fun h => by simp at h, ?_⟩ <;> simp <;> omega

lemma addB_true (G : Graph) (st : Alg1State) (a b : ℕ) (h : addB G st a b = true) :
    s(a, b) ∈ G.E ∧ (st.det a).flag = false ∧ (st.det b).flag = false := by
  simp only [addB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma count_new (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ) (hab : a ≠ b)
    (u : ℕ) :
    ((alg1Step D Dhat G ν st (a, b)).det u).count =
      (st.det u).count + (if addB G st a b = true ∧ (u = a ∨ u = b) then 1 else 0) := by
  by_cases hua : u = a
  · subst hua
    rw [step_det_a D Dhat G ν st u b hab, inc_count]
    by_cases h : addB G st u b = true
    · obtain ⟨_, hf, _⟩ := addB_true G st u b h
      simp [h, hf]
    · by_cases hf : (st.det u).flag = true <;> simp [h, hf]
  · by_cases hub : u = b
    · subst hub
      rw [step_det_b D Dhat G ν st a u, inc_count]
      by_cases h : addB G st a u = true
      · obtain ⟨_, _, hf⟩ := addB_true G st a u h
        simp [h, hf]
      · by_cases hf : (st.det u).flag = true <;> simp [h, hf]
    · rw [step_det_other D Dhat G ν st a b u hua hub]
      simp [hua, hub]

lemma card_filter_insert (H : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (u : ℕ) (he : e ∉ H) :
    ((insert e H).filter (fun x => u ∈ x)).card =
      (H.filter (fun x => u ∈ x)).card + (if u ∈ e then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases hu : u ∈ e
  · rw [if_pos hu, if_pos hu, Finset.card_insert_of_notMem (by simp [he])]
  · rw [if_neg hu, if_neg hu]; simp

lemma det_nb (D Dhat : ℕ) (τ : ℝ) (noise : ℕ → ℝ) (β : ℝ) (hβ : β = 0 ∨ β = 1) (old : Detector)
    (hn : ∃ n : ℕ, old.count = n) (hfl : β = 1 → old.flag = false)
    (hI : (old.flag = false → old.count < Dhat) ∧ (old.flag = true → (D : ℝ) ≤ old.count) ∧
      old.count ≤ Dhat)
    (hnb : badStep D Dhat old (old.increment τ noise β) = false) :
    ((old.increment τ noise β).flag = false → (old.increment τ noise β).count < Dhat) ∧
    ((old.increment τ noise β).flag = true → (D : ℝ) ≤ (old.increment τ noise β).count) ∧
    (old.increment τ noise β).count ≤ Dhat := by
  simp only [badStep, decide_eq_false_iff_not, not_or, not_and] at hnb
  obtain ⟨h1, h2⟩ := hnb
  have hc := inc_count τ noise β old
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨fun hf => ?_, fun hf => ?_, ?_⟩
  · by_contra hc'; push_neg at hc'; exact h2 hc' hf
  · by_cases hof : old.flag = true
    · rw [hc, if_pos hof]; exact hI2 hof
    · have hof' : old.flag = false := by simpa using hof
      by_contra hlt; push_neg at hlt
      exact h1 hof' hf hlt
  · by_cases hof : old.flag = true
    · rw [hc, if_pos hof]; exact hI3
    · have hof' : old.flag = false := by simpa using hof
      rw [hc, if_neg hof]
      have := hI1 hof'
      obtain ⟨n, hn⟩ := hn
      rw [hn] at this ⊢
      have hn' : n < Dhat := by exact_mod_cast this
      rcases hβ with rfl | rfl
      · simp; exact_mod_cast hn'.le
      · have : n + 1 ≤ Dhat := hn'
        exact_mod_cast this

lemma step_Q (D Dhat : ℕ) (hD : 0 < D) (hDD : D < Dhat) (G : Graph) (ν : ℕ → ℕ → ℝ)
    (st : Alg1State) (a b : ℕ) (hab : a < b) (hfresh : s(a, b) ∉ st.H)
    (hQ : Q D Dhat G st) : Q D Dhat G (alg1Step D Dhat G ν st (a, b)) := by
  obtain ⟨hH, hc, hbad⟩ := hQ
  have hne : a ≠ b := hab.ne
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [step_H] at he
    by_cases h : addB G st a b = true
    · rw [if_pos h] at he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact (addB_true G st a b h).1
      · exact hH e he
    · rw [if_neg h] at he; exact hH e he
  · intro u
    rw [count_new D Dhat G ν st a b hne, hc u, step_H]
    by_cases h : addB G st a b = true
    · rw [if_pos h, card_filter_insert _ _ _ hfresh]
      have : (u ∈ s(a, b)) ↔ (u = a ∨ u = b) := by simp [Sym2.mem_iff]
      by_cases hu : u = a ∨ u = b
      · simp [h, hu, this.2 hu]
      · simp [h, hu, mt this.1 hu]
    · simp [h]
  · intro hnb
    rw [step_bad] at hnb
    simp only [Bool.or_eq_false_iff] at hnb
    obtain ⟨⟨hnb0, hba⟩, hbb⟩ := hnb
    have hI := hbad hnb0
    have hβ : (if addB G st a b = true then (1:ℝ) else 0) = 0 ∨
        (if addB G st a b = true then (1:ℝ) else 0) = 1 := by
      by_cases h : addB G st a b = true <;> simp [h]
    intro u
    by_cases hua : u = a
    · subst hua
      rw [step_det_a D Dhat G ν st u b hne]
      refine det_nb D Dhat _ _ _ hβ _ ⟨_, hc u⟩ ?_ (hI u) hba
      intro h1
      by_cases h : addB G st u b = true
      · exact (addB_true G st u b h).2.1
      · simp [h] at h1
    · by_cases hub : u = b
      · subst hub
        rw [step_det_b D Dhat G ν st a u]
        refine det_nb D Dhat _ _ _ hβ _ ⟨_, hc u⟩ ?_ (hI u) hbb
        intro h1
        by_cases h : addB G st a u = true
        · exact (addB_true G st a u h).2.2
        · simp [h] at h1
      · rw [step_det_other D Dhat G ν st a b u hua hub]
        exact hI u

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 < p.2 := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, _, v, ⟨_, huv⟩, rfl⟩ := hp
  exact huv

lemma lexPairs_mem (V : Finset ℕ) (a b : ℕ) (ha : a ∈ V) (hb : b ∈ V) (hab : a < b) :
    (a, b) ∈ lexPairs V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq]
  exact ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩

lemma lexPairs_nodup (V : Finset ℕ) : (lexPairs V).Nodup := by
  unfold lexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (f := fun v : ℕ => (_, v)) (fun x y h => by simpa using h)
    exact (Finset.sort_nodup _ _).filter _
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x _ y _ hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have := congrArg Prod.fst hw
    simp only at this
    exact hxy this.symm

lemma foldQ (D Dhat : ℕ) (hD : 0 < D) (hDD : D < Dhat) (G : Graph) (ν : ℕ → ℕ → ℝ)
    (l : List (ℕ × ℕ)) : l.Nodup → (∀ p ∈ l, p.1 < p.2) →
    Q D Dhat G (l.foldl (alg1Step D Dhat G ν) Alg1State.init) ∧
    (∀ e ∈ (l.foldl (alg1Step D Dhat G ν) Alg1State.init).H, ∃ p ∈ l, e = s(p.1, p.2)) := by
  induction l using List.reverseRecOn with
  | nil => intro _ _; exact ⟨Q_init D Dhat hD hDD G, by simp [Alg1State.init]⟩
  | append_singleton l p ih =>
    intro hnd hlt
    rw [List.nodup_append] at hnd
    obtain ⟨hnd1, _, hdisj⟩ := hnd
    obtain ⟨hQ, hHm⟩ := ih hnd1 (fun q hq => hlt q (by simp [hq]))
    have hpl : p ∉ l := fun h => hdisj p h p (by simp) rfl
    have hp := hlt p (by simp)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨a, b⟩ := p
    have hfresh : s(a, b) ∉ (l.foldl (alg1Step D Dhat G ν) Alg1State.init).H := by
      intro h
      obtain ⟨q, hq, hqe⟩ := hHm _ h
      have hq' := hlt q (by simp [hq])
      simp only [Sym2.eq_iff] at hqe
      rcases hqe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpl (by obtain ⟨q1, q2⟩ := q; simp_all)
      · simp only at hp hq'; omega
    refine ⟨step_Q D Dhat hD hDD G ν _ a b hp hfresh hQ, ?_⟩
    intro e he
    rw [step_H] at he
    by_cases h : addB G (l.foldl (alg1Step D Dhat G ν) Alg1State.init) a b = true
    · rw [if_pos h] at he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact ⟨(a, b), by simp, rfl⟩
      · obtain ⟨q, hq, hqe⟩ := hHm e he
        exact ⟨q, by simp [hq], hqe⟩
    · rw [if_neg h] at he
      obtain ⟨q, hq, hqe⟩ := hHm e he
      exact ⟨q, by simp [hq], hqe⟩

lemma step_flag_mono (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (st : Alg1State) (a b : ℕ)
    (hab : a < b) (u : ℕ) (h : (st.det u).flag = true) :
    ((alg1Step D Dhat G ν st (a, b)).det u).flag = true := by
  by_cases hua : u = a
  · subst hua; rw [step_det_a D Dhat G ν st u b hab.ne]; exact inc_flag_true _ _ _ _ h
  · by_cases hub : u = b
    · subst hub; rw [step_det_b D Dhat G ν st a u]; exact inc_flag_true _ _ _ _ h
    · rw [step_det_other D Dhat G ν st a b u hua hub]; exact h

lemma foldl_flag_mono (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 < p.2) (st : Alg1State) (u : ℕ) (h : (st.det u).flag = true) :
    (((l.foldl (alg1Step D Dhat G ν) st)).det u).flag = true := by
  induction l generalizing st with
  | nil => exact h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    exact ih (fun q hq => hl q (by simp [hq])) _
      (step_flag_mono D Dhat G ν st a b (hl (a, b) (by simp)) u h)

lemma foldl_H_mono (D Dhat : ℕ) (G : Graph) (ν : ℕ → ℕ → ℝ) (l : List (ℕ × ℕ))
    (st : Alg1State) : st.H ⊆ (l.foldl (alg1Step D Dhat G ν) st).H := by
  induction l generalizing st with
  | nil => exact Finset.Subset.refl _
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    refine Finset.Subset.trans ?_ (ih _)
    rw [step_H]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _

lemma exists_ordered (G : Graph) (e : Sym2 ℕ) (he : e ∈ G.E) :
    ∃ a b, a < b ∧ e = s(a, b) ∧ a ∈ G.V ∧ b ∈ G.V := by
  induction e using Sym2.ind with
  | _ a b =>
    have hdiag := G.loopless _ he
    have ha := G.edge_subset _ he a (by simp)
    have hb := G.edge_subset _ he b (by simp)
    rcases lt_trichotomy a b with h | h | h
    · exact ⟨a, b, h, rfl, ha, hb⟩
    · exact absurd (by simp [h]) hdiag
    · exact ⟨b, a, h, Sym2.eq_swap, hb, ha⟩

lemma omitted_edge (D Dhat : ℕ) (hD : 0 < D) (hDD : D < Dhat) (G : Graph) (ν : ℕ → ℕ → ℝ)
    (hnb : (alg1Final D Dhat G ν).bad = false) (e : Sym2 ℕ) (he : e ∈ G.E)
    (hne : e ∉ (alg1Final D Dhat G ν).H) :
    ∃ x ∈ e, (D : ℝ) ≤ (((alg1Final D Dhat G ν).H.filter (fun f => x ∈ f)).card : ℝ) := by
  obtain ⟨a, b, hab, rfl, ha, hb⟩ := exists_ordered G e he
  have hQ : Q D Dhat G (alg1Final D Dhat G ν) :=
    (foldQ D Dhat hD hDD G ν (lexPairs G.V) (lexPairs_nodup _) (lexPairs_lt _)).1
  obtain ⟨s, t, hst⟩ := List.append_of_mem (lexPairs_mem G.V a b ha hb hab)
  have hlt : ∀ p ∈ lexPairs G.V, p.1 < p.2 := lexPairs_lt _
  have hfin : alg1Final D Dhat G ν = t.foldl (alg1Step D Dhat G ν)
      (alg1Step D Dhat G ν (s.foldl (alg1Step D Dhat G ν) Alg1State.init) (a, b)) := by
    unfold alg1Final; rw [hst, List.foldl_append, List.foldl_cons]
  set st1 := s.foldl (alg1Step D Dhat G ν) Alg1State.init
  have htlt : ∀ p ∈ t, p.1 < p.2 := fun p hp => hlt p (by rw [hst]; simp [hp])
  have hadd : addB G st1 a b = false := by
    by_contra h
    have h' : addB G st1 a b = true := by simpa using h
    apply hne
    rw [hfin]
    refine foldl_H_mono D Dhat G ν t _ ?_
    rw [step_H, if_pos h']
    exact Finset.mem_insert_self _ _
  have hmem : s(a, b) ∈ G.E := he
  have hflag : (st1.det a).flag = true ∨ (st1.det b).flag = true := by
    by_contra hcon
    push_neg at hcon
    have h' : addB G st1 a b = true := by
      simp [addB, hmem, hcon.1, hcon.2]
    rw [hadd] at h'; exact absurd h' (by simp)
  have hnb' := hnb
  have hQ' := hQ.2.2 hnb
  have hc := hQ.2.1
  have hflags : ∀ x, (st1.det x).flag = true → ((alg1Final D Dhat G ν).det x).flag = true := by
    intro x hx
    rw [hfin]
    exact foldl_flag_mono D Dhat G ν t htlt _ x (step_flag_mono D Dhat G ν st1 a b hab x hx)
  rcases hflag with h | h
  · refine ⟨a, by simp, ?_⟩
    rw [← hc a]; exact (hQ' a).2.1 (hflags a h)
  · refine ⟨b, by simp, ?_⟩
    rw [← hc b]; exact (hQ' b).2.1 (hflags b h)

lemma we_E (G : Graph) (F : Finset (Sym2 ℕ)) (h : ∀ e ∈ F, e ∈ G.E) : (G.withEdges F).E = F := by
  unfold Graph.withEdges; exact Finset.filter_true_of_mem h

lemma out_props (D Dhat : ℕ) (hD : 0 < D) (hDD : D < Dhat) (F : Graph → Graph)
    (hF : IsFallbackRule Dhat F) (G : Graph) (ν : ℕ → ℕ → ℝ) :
    ((alg1Out D Dhat F G ν).SpanningSubgraph G ∧ (alg1Out D Dhat F G ν).Bounded Dhat ∧
      (G.Bounded D → alg1Out D Dhat F G ν = G)) ∧ G.EdgePreserving D (alg1Out D Dhat F G ν) := by
  unfold alg1Out
  have hDD' : (D : ℝ) + 1 ≤ Dhat := by exact_mod_cast hDD
  by_cases hbad : (alg1Final D Dhat G ν).bad = true
  · rw [if_pos hbad]
    obtain ⟨hsp, hbd, hmax⟩ := hF G
    refine ⟨⟨hsp, hbd, fun hG => ?_⟩, fun e he hne => ?_⟩
    · apply NodeStableProj.Main.Graph.ext hsp.1
      apply Finset.Subset.antisymm hsp.2
      intro e he
      by_contra hne
      obtain ⟨x, hx, hlt⟩ := hmax e he hne
      have hxV := G.edge_subset e he x hx
      have h1 : (F G).deg x ≤ G.deg x := Finset.card_le_card (Finset.filter_subset_filter _ hsp.2)
      have h2 := hG x hxV
      have : ((F G).deg x : ℝ) ≤ D := le_trans (by exact_mod_cast h1) h2
      linarith
    · obtain ⟨x, hx, hlt⟩ := hmax e he hne
      exact ⟨x, hx, by linarith⟩
  · have hnb : (alg1Final D Dhat G ν).bad = false := by simpa using hbad
    rw [if_neg hbad]
    have hQ : Q D Dhat G (alg1Final D Dhat G ν) :=
      (foldQ D Dhat hD hDD G ν (lexPairs G.V) (lexPairs_nodup _) (lexPairs_lt _)).1
    obtain ⟨hH, hc, hb⟩ := hQ
    have hE := we_E G (alg1Final D Dhat G ν).H hH
    have hdeg : ∀ u, ((projTilde D Dhat G ν).deg u : ℝ) =
        (((alg1Final D Dhat G ν).H.filter (fun f => u ∈ f)).card : ℝ) := by
      intro u; unfold projTilde Graph.deg; rw [hE]
    have hedge : G.EdgePreserving D (projTilde D Dhat G ν) := by
      intro e he hne
      have : e ∉ (alg1Final D Dhat G ν).H := by
        intro h; apply hne; unfold projTilde; rw [hE]; exact h
      obtain ⟨x, hx, hle⟩ := omitted_edge D Dhat hD hDD G ν hnb e he this
      exact ⟨x, hx, by rw [hdeg]; exact hle⟩
    refine ⟨⟨⟨rfl, ?_⟩, ?_, fun hG => ?_⟩, hedge⟩
    · unfold projTilde; rw [hE]; exact hH
    · intro u _; rw [hdeg, ← hc u]; exact (hb hnb u).2.2
    · refine NodeStableProj.Main.Graph.ext (show (projTilde D Dhat G ν).V = G.V from rfl) ?_
      apply Finset.Subset.antisymm
      · show (projTilde D Dhat G ν).E ⊆ G.E
        unfold projTilde; rw [hE]; exact hH
      · intro e he
        by_contra hne
        obtain ⟨x, hx, hle⟩ := hedge e he hne
        have hxV := G.edge_subset e he x hx
        have h2 := hG x hxV
        have hle' : G.deg x ≤ (projTilde D Dhat G ν).deg x := by
          have : (G.deg x : ℝ) ≤ (projTilde D Dhat G ν).deg x := le_trans h2 hle
          exact_mod_cast this
        have hsub : (projTilde D Dhat G ν).E.filter (fun f => x ∈ f) ⊆ G.E.filter (fun f => x ∈ f) := by
          apply Finset.filter_subset_filter
          unfold projTilde; rw [hE]; exact fun f hf => hH f hf
        have heq := Finset.eq_of_subset_of_card_le hsub hle'
        have : e ∈ G.E.filter (fun f => x ∈ f) := by simp [he, hx]
        rw [← heq] at this
        exact hne (Finset.mem_filter.1 this).1

theorem chk_lemma_3_3_projection (D Dhat : ℕ) (εt : ℝ) (hD : 0 < D) (hDD : D < Dhat)
    (hεt : 0 < εt) (F : Graph → Graph) (hF : IsFallbackRule Dhat F) :
    IsProjection D Dhat (alg1Law D Dhat εt F) ∧
      ∀ G : Graph, ∀ᵐ H ∂(alg1Law D Dhat εt F G), G.EdgePreserving D H := by
  have key : ∀ G : Graph, ∀ᵐ H ∂(alg1Law D Dhat εt F G),
      (H.SpanningSubgraph G ∧ H.Bounded Dhat ∧ (G.Bounded D → H = G)) ∧ G.EdgePreserving D H := by
    intro G
    unfold alg1Law
    by_cases hm : AEMeasurable (fun ν => alg1Out D Dhat F G (extendNoise ν)) (noiseLaw εt G.V)
    · rw [ae_map_iff hm MeasurableSet.of_discrete]
      exact Filter.Eventually.of_forall fun ν => out_props D Dhat hD hDD F hF G _
    · rw [Measure.map_of_not_aemeasurable hm]; simp
  refine ⟨⟨by exact_mod_cast hD, by exact_mod_cast hDD, fun G => ?_⟩, fun G => ?_⟩
  · filter_upwards [key G] with H hH using hH.1
  · filter_upwards [key G] with H hH using hH.2

end NodeStableProj.Dev.Proj

theorem solution : type_of% @NodeStableProj.Dev.Proj.chk_lemma_3_3_projection := @NodeStableProj.Dev.Proj.chk_lemma_3_3_projection
