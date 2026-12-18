-- Prove2me | solution 1 for DynamicPFClustering.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:43:34.723032+00:00
-- url     : https://prove2.me/submissions/7edadd9a-6d29-464f-8d96-b5e0d9beaef4

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

open Classical

noncomputable section
namespace DynamicPFClustering

namespace GC

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Invariant of reachable GreedyCapture states. -/
structure Inv (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (s : GreedyCaptureState Agent X) : Prop where
  working_sub : s.working ⊆ N
  group_sub : ∀ G ∈ s.groups, G ⊆ N
  group_disj_working : ∀ G ∈ s.groups, Disjoint G s.working
  group_card : ∀ G ∈ s.groups, h ≤ G.card
  pairwise : ∀ G ∈ s.groups, ∀ H ∈ s.groups, G ≠ H → Disjoint G H
  serve_feasible : ∀ G ∈ s.groups, s.serve G ∈ P.feasible
  serve_close : ∀ G ∈ s.groups, ∀ g ∈ G, dist (P.location g) (s.serve G) ≤ s.delta
  serve_tight : ∀ G ∈ s.groups, ∀ g ∈ G, dist (P.location g) (s.serve G) ≤ P.ballRadius G
  delta_nonneg : 0 ≤ s.delta
  no_early : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
    (s.working.filter fun i => dist (P.location i) y ≤ r).card < h
  hits_far : ∀ H ∈ s.groups, ∀ i ∈ s.working, s.delta ≤ dist (P.location i) (s.serve H)

theorem filter_card_mono (W W' : Finset Agent) (hW : W' ⊆ W) (p : Agent → Prop) :
    (W'.filter p).card ≤ (W.filter p).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ hW)

theorem inv_init (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h) :
    Inv P N h { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } where
  working_sub := le_rfl
  group_sub := by simp
  group_disj_working := by simp
  group_card := by simp
  pairwise := by simp
  serve_feasible := by simp
  serve_close := by simp
  serve_tight := by simp
  delta_nonneg := le_rfl
  no_early := by
    intro r hr y _
    have : (N.filter fun i => dist (P.location i) y ≤ r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ hi
      exact absurd (lt_of_le_of_lt dist_nonneg (lt_of_le_of_lt hi hr)) (lt_irrefl _)
    rw [this]; simp only [Finset.card_empty]; omega
  hits_far := by simp

/-- The no-event condition implies the counting bound for all radii below the next event. -/
theorem no_early_step (P : Problem Agent X) (h : ℕ) (s : GreedyCaptureState Agent X)
    (nd : ℝ) (W' : Finset Agent) (hW : W' ⊆ s.working)
    (hold : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
      (s.working.filter fun i => dist (P.location i) y ≤ r).card < h)
    (hne : NoGreedyEventBefore P h s nd) :
    ∀ r, r < nd → ∀ y ∈ P.feasible, (W'.filter fun i => dist (P.location i) y ≤ r).card < h := by
  intro r hr y hy
  refine lt_of_le_of_lt (filter_card_mono _ _ hW _) ?_
  by_cases hrd : r < s.delta
  · exact hold r hrd y hy
  · exact (hne r (not_lt.1 hrd) hr).2 y hy

/-- Groups captured at an open event are enclosed by the capturing center within their minimum
enclosing radius. -/
theorem open_tight (P : Problem Agent X) (h : ℕ) (hh : 1 ≤ h) (s : GreedyCaptureState Agent X)
    (nd : ℝ) (c : X)
    (hold : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
      (s.working.filter fun i => dist (P.location i) y ≤ r).card < h)
    (hne : NoGreedyEventBefore P h s nd)
    (hB : h ≤ (s.working.filter fun i => dist (P.location i) c ≤ nd).card) :
    ∀ g ∈ (s.working.filter fun i => dist (P.location i) c ≤ nd),
      dist (P.location g) c ≤ P.ballRadius (s.working.filter fun i => dist (P.location i) c ≤ nd) := by
  set B := s.working.filter fun i => dist (P.location i) c ≤ nd with hBdef
  intro g hg
  by_contra hlt
  push_neg at hlt
  have hgB : dist (P.location g) c ≤ nd := (Finset.mem_filter.1 hg).2
  have hρ : P.ballRadius B < nd := lt_of_lt_of_le hlt hgB
  have hcnt := no_early_step P h s nd s.working le_rfl hold hne (P.ballRadius B) hρ
    (P.ballCenter B) (P.ballCenter_feasible B)
  have hsub : B ⊆ s.working.filter fun i => dist (P.location i) (P.ballCenter B) ≤ P.ballRadius B := by
    intro i hi
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hi).1, P.ball_contains B i hi⟩
  have := Finset.card_le_card hsub
  omega

theorem inv_step (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h)
    (s s' : GreedyCaptureState Agent X) (hI : Inv P N h s) (hst : GreedyCaptureStep P h s s') :
    Inv P N h s' := by
  obtain ⟨hd, hd0, hcase⟩ := hst
  rcases hcase with ⟨G, hG, hne, hhit, hw, hg, hs⟩ | ⟨c, hc, hB, hne, hw, hg, hsB, hsH⟩
  · -- hit event
    have hWsub : s'.working ⊆ s.working := by rw [hw]; exact Finset.sdiff_subset
    exact {
      working_sub := hWsub.trans hI.working_sub
      group_sub := by rw [hg]; exact hI.group_sub
      group_disj_working := by
        rw [hg]; intro H hH; exact (hI.group_disj_working H hH).mono_right hWsub
      group_card := by rw [hg]; exact hI.group_card
      pairwise := by rw [hg]; exact hI.pairwise
      serve_feasible := by rw [hg, hs]; exact hI.serve_feasible
      serve_close := by
        rw [hg, hs]; intro H hH g hgH; exact (hI.serve_close H hH g hgH).trans hd
      serve_tight := by rw [hg, hs]; exact hI.serve_tight
      delta_nonneg := hd0
      no_early := no_early_step P h s s'.delta s'.working hWsub hI.no_early hne
      hits_far := by
        rw [hg, hs]
        intro H hH i hi
        rw [hw] at hi
        obtain ⟨hiw, hinot⟩ := Finset.mem_sdiff.1 hi
        by_contra hlt
        push_neg at hlt
        by_cases hrd : dist (P.location i) (s.serve H) < s.delta
        · exact absurd (hI.hits_far H hH i hiw) (not_le.2 hrd)
        · have := (hne _ (not_lt.1 hrd) hlt).1 H hH
          rw [Finset.filter_eq_empty_iff] at this
          exact this hiw le_rfl }
  · -- open event
    set B := s.working.filter fun i => dist (P.location i) c ≤ s'.delta with hBdef
    have hWsub : s'.working ⊆ s.working := by rw [hw]; exact Finset.sdiff_subset
    have hBsub : B ⊆ s.working := Finset.filter_subset _ _
    have hBne : B.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hh hB)
    have hBnot : B ∉ s.groups := by
      intro hBg
      obtain ⟨x, hx⟩ := hBne
      exact Finset.disjoint_left.1 (hI.group_disj_working B hBg) hx (hBsub hx)
    have htight := open_tight P h hh s s'.delta c hI.no_early hne hB
    exact {
      working_sub := hWsub.trans hI.working_sub
      group_sub := by
        rw [hg]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · exact hBsub.trans hI.working_sub
        · exact hI.group_sub H hH
      group_disj_working := by
        rw [hg, hw]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · exact Finset.disjoint_sdiff
        · exact (hI.group_disj_working H hH).mono_right Finset.sdiff_subset
      group_card := by
        rw [hg]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · exact hB
        · exact hI.group_card H hH
      pairwise := by
        rw [hg]; intro G1 hG1 G2 hG2 hne12
        rcases Finset.mem_insert.1 hG1 with rfl | hG1 <;>
          rcases Finset.mem_insert.1 hG2 with rfl | hG2
        · exact absurd rfl hne12
        · exact ((hI.group_disj_working G2 hG2).mono_right hBsub).symm
        · exact (hI.group_disj_working G1 hG1).mono_right hBsub
        · exact hI.pairwise G1 hG1 G2 hG2 hne12
      serve_feasible := by
        rw [hg]; intro H hH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]; exact hc
        · rw [hsH H hH]; exact hI.serve_feasible H hH
      serve_close := by
        rw [hg]; intro H hH g hgH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]; exact (Finset.mem_filter.1 hgH).2
        · rw [hsH H hH]; exact (hI.serve_close H hH g hgH).trans hd
      serve_tight := by
        rw [hg]; intro H hH g hgH
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]; exact htight g hgH
        · rw [hsH H hH]; exact hI.serve_tight H hH g hgH
      delta_nonneg := hd0
      no_early := no_early_step P h s s'.delta s'.working hWsub hI.no_early hne
      hits_far := by
        rw [hg]
        intro H hH i hi
        rw [hw] at hi
        obtain ⟨hiw, hinot⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 hH with rfl | hH
        · rw [hsB]
          by_contra hlt; push_neg at hlt
          exact hinot (Finset.mem_filter.2 ⟨hiw, hlt.le⟩)
        · rw [hsH H hH]
          by_contra hlt
          push_neg at hlt
          by_cases hrd : dist (P.location i) (s.serve H) < s.delta
          · exact absurd (hI.hits_far H hH i hiw) (not_le.2 hrd)
          · have := (hne _ (not_lt.1 hrd) hlt).1 H hH
            rw [Finset.filter_eq_empty_iff] at this
            exact this hiw le_rfl }

theorem inv_reach (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h)
    (s : GreedyCaptureState Agent X)
    (hr : Relation.ReflTransGen (GreedyCaptureStep P h)
      { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } s) :
    Inv P N h s := by
  induction hr with
  | refl => exact inv_init P N h hh
  | tail _ hst ih => exact inv_step P N h hh _ _ ih hst

theorem h_pos_of_gc {P : Problem Agent X} {N : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} {serve : Group Agent → X}
    (H : GreedyCapture P N h groups serve) : 1 ≤ h := by
  obtain ⟨f, _, hc, _⟩ := H
  omega

/-- Output properties of GreedyCapture. -/
theorem output_props {P : Problem Agent X} {N : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} {serve : Group Agent → X}
    (H : GreedyCapture P N h groups serve) :
    (∀ G ∈ groups, G ⊆ N) ∧ (∀ G ∈ groups, h ≤ G.card) ∧
    (∀ G ∈ groups, ∀ H ∈ groups, G ≠ H → Disjoint G H) ∧
    (∀ G ∈ groups, serve G ∈ P.feasible) ∧
    (∀ G ∈ groups, ∀ g ∈ G, dist (P.location g) (serve G) ≤ P.ballRadius G) := by
  have hh := h_pos_of_gc H
  obtain ⟨f, hr, _, rfl, rfl⟩ := H
  have I := inv_reach P N h hh f hr
  exact ⟨I.group_sub, I.group_card, I.pairwise, I.serve_feasible, I.serve_tight⟩

/-- Coverage (the corrected Lemma 5.3, in the form used downstream). -/
theorem cover {P : Problem Agent X} {N : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} {serve : Group Agent → X}
    (H : GreedyCapture P N h groups serve)
    (S : Group Agent) (y : X) (r : ℝ) (hS : S ⊆ N) (hcard : h ≤ S.card) (hy : y ∈ P.feasible)
    (hr : ∀ i ∈ S, dist (P.location i) y ≤ r) :
    ∃ G ∈ groups, ∃ p ∈ S, (∀ g ∈ G, dist (P.location g) (serve G) ≤ r) ∧
      dist (P.location p) (serve G) ≤ r := by
  have hh := h_pos_of_gc H
  obtain ⟨f, hreach, hfc, rfl, rfl⟩ := H
  let Good : GreedyCaptureState Agent X → Agent → Prop := fun s p =>
    ∃ G ∈ s.groups, (∀ g ∈ G, dist (P.location g) (s.serve G) ≤ r) ∧
      dist (P.location p) (s.serve G) ≤ r
  have hSne : S.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hh hcard)
  have hr0 : 0 ≤ r := by
    obtain ⟨i, hi⟩ := hSne; exact le_trans dist_nonneg (hr i hi)
  -- Good persists along steps
  have good_step : ∀ s s' p, GreedyCaptureStep P h s s' → Good s p → Good s' p := by
    intro s s' p hst ⟨G, hG, hGr, hp⟩
    obtain ⟨_, _, hcase⟩ := hst
    rcases hcase with ⟨_, _, _, _, _, hg, hs⟩ | ⟨c, _, _, _, _, hg, _, hsH⟩
    · exact ⟨G, by rw [hg]; exact hG, by rw [hs]; exact hGr, by rw [hs]; exact hp⟩
    · exact ⟨G, by rw [hg]; exact Finset.mem_insert_of_mem hG, by rw [hsH G hG]; exact hGr,
        by rw [hsH G hG]; exact hp⟩
  let Q : GreedyCaptureState Agent X → Prop := fun s =>
    (s.delta ≤ r ∧ ∀ p ∈ S, p ∉ s.working → Good s p) ∨ ∃ p ∈ S, p ∉ s.working ∧ Good s p
  have hQ : ∀ s, Relation.ReflTransGen (GreedyCaptureStep P h)
      { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } s → Q s := by
    intro s hs
    induction hs with
    | refl =>
      left
      refine ⟨hr0, fun p hp hpn => absurd (hS hp) hpn⟩
    | tail hreach' hst ih =>
      rename_i b c
      have I := inv_reach P N h hh b hreach'
      have hstep := hst
      obtain ⟨hd, hd0, hcase⟩ := hst
      rcases ih with ⟨hbr, hgood⟩ | ⟨p, hpS, hpw, hpg⟩
      · by_cases hcr : c.delta ≤ r
        · left
          refine ⟨hcr, fun p hpS hpn => ?_⟩
          by_cases hpb : p ∈ b.working
          · -- p removed at this step
            rcases hcase with ⟨G, hG, _, _, hw, hg, hs⟩ | ⟨c0, _, _, _, hw, hg, hsB, _⟩
            · rw [hw] at hpn
              have hph : dist (P.location p) (b.serve G) ≤ c.delta := by
                by_contra hlt
                exact hpn (Finset.mem_sdiff.2 ⟨hpb, fun hm => hlt (Finset.mem_filter.1 hm).2⟩)
              refine ⟨G, by rw [hg]; exact hG, ?_, by rw [hs]; exact hph.trans hcr⟩
              rw [hs]; intro g hgG
              exact ((I.serve_close G hG g hgG).trans hd).trans hcr
            · rw [hw] at hpn
              have hph : dist (P.location p) c0 ≤ c.delta := by
                by_contra hlt
                exact hpn (Finset.mem_sdiff.2 ⟨hpb, fun hm => hlt (Finset.mem_filter.1 hm).2⟩)
              refine ⟨b.working.filter fun i => dist (P.location i) c0 ≤ c.delta,
                by rw [hg]; exact Finset.mem_insert_self _ _, ?_, by rw [hsB]; exact hph.trans hcr⟩
              rw [hsB]; intro g hgG
              exact (Finset.mem_filter.1 hgG).2.trans hcr
          · exact good_step b c p hstep (hgood p hpS hpb)
        · push_neg at hcr
          by_cases hall : S ⊆ b.working
          · exfalso
            have hne : NoGreedyEventBefore P h b c.delta := by
              rcases hcase with ⟨_, _, hne, _⟩ | ⟨_, _, _, hne, _⟩ <;> exact hne
            have hcnt := (hne r hbr hcr).2 y hy
            have hsub : S ⊆ b.working.filter fun i => dist (P.location i) y ≤ r :=
              fun i hi => Finset.mem_filter.2 ⟨hall hi, hr i hi⟩
            have := Finset.card_le_card hsub
            omega
          · obtain ⟨p, hpS, hpb⟩ := Finset.not_subset.1 hall
            right
            have hWsub : c.working ⊆ b.working := by
              rcases hcase with ⟨_, _, _, _, hw, _⟩ | ⟨_, _, _, _, hw, _⟩ <;>
                rw [hw] <;> exact Finset.sdiff_subset
            exact ⟨p, hpS, fun hm => hpb (hWsub hm), good_step b c p hstep (hgood p hpS hpb)⟩
      · right
        have hWsub : c.working ⊆ b.working := by
          rcases hcase with ⟨_, _, _, _, hw, _⟩ | ⟨_, _, _, _, hw, _⟩ <;>
            rw [hw] <;> exact Finset.sdiff_subset
        exact ⟨p, hpS, fun hm => hpw (hWsub hm), good_step b c p hstep hpg⟩
  have hS' : ¬ S ⊆ f.working := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨p, hpS, hpf⟩ := Finset.not_subset.1 hS'
  rcases hQ f hreach with ⟨_, hgood⟩ | ⟨q, hqS, _, hqg⟩
  · obtain ⟨G, hG, hGr, hp⟩ := hgood p hpS hpf
    exact ⟨G, hG, p, hpS, hGr, hp⟩
  · obtain ⟨G, hG, hGr, hq⟩ := hqg
    exact ⟨G, hG, q, hqS, hGr, hq⟩

end GC

end DynamicPFClustering

open DynamicPFClustering in
theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (groups : GroupFamily Agent) (serve : DynamicPFClustering.Group Agent → X)
    (hout : GreedyCapture P N h groups serve)
    (S : DynamicPFClustering.Group Agent) (y : X) (r : ℝ)
    (hS : S ⊆ N) (hcard : h ≤ S.card) (hy : y ∈ P.feasible)
    (hmax : (∀ i ∈ S, dist (P.location i) y ≤ r) ∧
      ∃ i ∈ S, dist (P.location i) y = r) :
    ∃ G ∈ groups,
      dist (serve G) y ≤ 2 * r ∧ P.ballRadius G ≤ r ∧
      serve G ∈ P.feasible ∧ ∀ i ∈ G, dist (P.location i) (serve G) ≤ P.ballRadius G := by
  obtain ⟨_, hGcard, _, hfeas, htight⟩ := GC.output_props hout
  have hh := GC.h_pos_of_gc hout
  obtain ⟨G, hG, p, hpS, hGr, hp⟩ := GC.cover hout S y r hS hcard hy hmax.1
  refine ⟨G, hG, ?_, ?_, hfeas G hG, htight G hG⟩
  · calc dist (serve G) y ≤ dist (serve G) (P.location p) + dist (P.location p) y :=
          dist_triangle _ _ _
      _ ≤ r + r := by rw [dist_comm]; exact add_le_add hp (hmax.1 p hpS)
      _ = 2 * r := by ring
  · exact P.ball_minimal G (serve G) r (Finset.card_pos.1 (lt_of_lt_of_le hh (hGcard G hG)))
      (hfeas G hG) hGr
