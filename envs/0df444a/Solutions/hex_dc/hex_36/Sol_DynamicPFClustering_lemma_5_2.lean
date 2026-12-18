-- Prove2me | solution 1 for DynamicPFClustering.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:00:03.359996+00:00
-- url     : https://prove2.me/submissions/eb80aa91-ed1c-4115-8b29-450abd4f7474

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

open Classical


-- ===== Solutions/DPF/Greedy.lean =====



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


-- ===== Solutions/DPF/GreedyExists.lean =====



noncomputable section
namespace DynamicPFClustering

namespace GC

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Invariant used to build a terminating run. -/
structure EInv (P : Problem Agent X) (h : ℕ) (s : GreedyCaptureState Agent X) : Prop where
  delta_nonneg : 0 ≤ s.delta
  no_early : ∀ r, r < s.delta → ∀ y ∈ P.feasible,
    (s.working.filter fun i => dist (P.location i) y ≤ r).card < h
  hits_far : ∀ H ∈ s.groups, ∀ i ∈ s.working, s.delta ≤ dist (P.location i) (s.serve H)
  disj : ∀ G ∈ s.groups, Disjoint G s.working

theorem exists_final (P : Problem Agent X) (h : ℕ) (hh : 1 ≤ h) :
    ∀ n, ∀ s : GreedyCaptureState Agent X, s.working.card = n → EInv P h s →
      ∃ f, Relation.ReflTransGen (GreedyCaptureStep P h) s f ∧ f.working.card < h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn hE
  by_cases hsmall : s.working.card < h
  · exact ⟨s, Relation.ReflTransGen.refl, hsmall⟩
  push_neg at hsmall
  have hopen_ne : (s.working.powersetCard h).Nonempty := Finset.powersetCard_nonempty.2 hsmall
  set radii := (s.working.powersetCard h).image fun S => P.ballRadius S with hradii
  have hrad_ne : radii.Nonempty := hopen_ne.image _
  set δb := radii.min' hrad_ne with hδb
  obtain ⟨S0, hS0, hS0r⟩ := Finset.mem_image.1 (Finset.min'_mem radii hrad_ne)
  rw [← hδb] at hS0r
  have hS0sub : S0 ⊆ s.working := (Finset.mem_powersetCard.1 hS0).1
  have hS0card : S0.card = h := (Finset.mem_powersetCard.1 hS0).2
  have hS0ne : S0.Nonempty := Finset.card_pos.1 (by omega)
  -- counts below δb
  have below : ∀ r, r < δb → ∀ y ∈ P.feasible,
      (s.working.filter fun i => dist (P.location i) y ≤ r).card < h := by
    intro r hr y hy
    by_contra hge
    push_neg at hge
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hge
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    have hTr : P.ballRadius T ≤ r := P.ball_minimal T y r hTne hy
      (fun i hi => (Finset.mem_filter.1 (hT hi)).2)
    have hTm : T ∈ s.working.powersetCard h :=
      Finset.mem_powersetCard.2 ⟨hT.trans (Finset.filter_subset _ _), hTc⟩
    have : δb ≤ P.ballRadius T := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hTm)
    linarith
  have hdb : s.delta ≤ δb := by
    by_contra hlt
    push_neg at hlt
    have := hE.no_early δb hlt (P.ballCenter S0) (P.ballCenter_feasible S0)
    have hsub : S0 ⊆ s.working.filter fun i => dist (P.location i) (P.ballCenter S0) ≤ δb :=
      fun i hi => Finset.mem_filter.2 ⟨hS0sub hi, hS0r ▸ P.ball_contains S0 i hi⟩
    have := Finset.card_le_card hsub
    omega
  set hits := (s.groups ×ˢ s.working).image fun x => dist (P.location x.2) (s.serve x.1)
    with hhits
  have mem_hits : ∀ H ∈ s.groups, ∀ i ∈ s.working, dist (P.location i) (s.serve H) ∈ hits :=
    fun H hH i hi => Finset.mem_image.2 ⟨(H, i), Finset.mem_product.2 ⟨hH, hi⟩, rfl⟩
  by_cases hcase : ∃ hne : hits.Nonempty, hits.min' hne < δb
  · -- hit event
    obtain ⟨hne, hlt⟩ := hcase
    set δa := hits.min' hne with hδa
    obtain ⟨⟨H0, i0⟩, hx0, hx0r⟩ := Finset.mem_image.1 (Finset.min'_mem hits hne)
    rw [← hδa] at hx0r
    obtain ⟨hH0, hi0⟩ := Finset.mem_product.1 hx0
    simp only at hH0 hi0 hx0r
    have hmin : ∀ H ∈ s.groups, ∀ i ∈ s.working, δa ≤ dist (P.location i) (s.serve H) := by
      intro H hH i hi
      exact Finset.min'_le _ _ (mem_hits H hH i hi)
    set hit := s.working.filter fun i => dist (P.location i) (s.serve H0) ≤ δa with hhit
    have hi0hit : i0 ∈ hit := Finset.mem_filter.2 ⟨hi0, hx0r.le⟩
    let s' : GreedyCaptureState Agent X :=
      { delta := δa, working := s.working \ hit, groups := s.groups, serve := s.serve }
    have hda : s.delta ≤ δa := hE.hits_far H0 hH0 i0 hi0 |>.trans hx0r.le
    have hne' : NoGreedyEventBefore P h s δa := by
      intro r hr1 hr2
      refine ⟨fun H hH => ?_, fun y hy => below r (hr2.trans hlt) y hy⟩
      rw [Finset.filter_eq_empty_iff]
      intro i hi hle
      linarith [hmin H hH i hi]
    have hstep : GreedyCaptureStep P h s s' :=
      ⟨hda, le_trans hE.delta_nonneg hda, Or.inl ⟨H0, hH0, hne', ⟨i0, hi0hit⟩, rfl, rfl, rfl⟩⟩
    have hcard : s'.working.card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) ⟨i0, hi0hit⟩)
    have hE' : EInv P h s' := {
      delta_nonneg := le_trans hE.delta_nonneg hda
      no_early := no_early_step P h s δa s'.working Finset.sdiff_subset hE.no_early hne'
      hits_far := fun H hH i hi => hmin H hH i (Finset.mem_sdiff.1 hi).1
      disj := fun G hG => (hE.disj G hG).mono_right Finset.sdiff_subset }
    obtain ⟨f, hf, hfc⟩ := ih _ hcard s' rfl hE'
    exact ⟨f, Relation.ReflTransGen.head hstep hf, hfc⟩
  · -- open event
    push_neg at hcase
    set c := P.ballCenter S0 with hc
    set B := s.working.filter fun i => dist (P.location i) c ≤ δb with hB
    have hS0B : S0 ⊆ B :=
      fun i hi => Finset.mem_filter.2 ⟨hS0sub hi, hS0r ▸ P.ball_contains S0 i hi⟩
    have hBcard : h ≤ B.card := hS0card ▸ Finset.card_le_card hS0B
    have hBne : B.Nonempty := hS0ne.mono hS0B
    have hmin : ∀ H ∈ s.groups, ∀ i ∈ s.working, δb ≤ dist (P.location i) (s.serve H) := by
      intro H hH i hi
      have hmem : dist (P.location i) (s.serve H) ∈ hits := mem_hits H hH i hi
      exact (hcase ⟨_, hmem⟩).trans (Finset.min'_le _ _ hmem)
    have hBnot : B ∉ s.groups := by
      intro hBg
      obtain ⟨x, hx⟩ := hBne
      exact Finset.disjoint_left.1 (hE.disj B hBg) hx (Finset.mem_filter.1 hx).1
    let s' : GreedyCaptureState Agent X :=
      { delta := δb, working := s.working \ B, groups := insert B s.groups,
        serve := Function.update s.serve B c }
    have hne' : NoGreedyEventBefore P h s δb := by
      intro r hr1 hr2
      refine ⟨fun H hH => ?_, fun y hy => below r hr2 y hy⟩
      rw [Finset.filter_eq_empty_iff]
      intro i hi hle
      linarith [hmin H hH i hi]
    have hserveH : ∀ H ∈ s.groups, s'.serve H = s.serve H := by
      intro H hH
      have : H ≠ B := fun e => hBnot (e ▸ hH)
      simp [s', Function.update_of_ne this]
    have hstep : GreedyCaptureStep P h s s' :=
      ⟨hdb, le_trans hE.delta_nonneg hdb, Or.inr ⟨c, P.ballCenter_feasible S0, hBcard, hne',
        rfl, rfl, Function.update_self _ _ _, hserveH⟩⟩
    have hcard : s'.working.card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.sdiff_ssubset (Finset.filter_subset _ _) hBne)
    have hE' : EInv P h s' := {
      delta_nonneg := le_trans hE.delta_nonneg hdb
      no_early := no_early_step P h s δb s'.working Finset.sdiff_subset hE.no_early hne'
      hits_far := by
        intro H hH i hi
        obtain ⟨hiw, hiB⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 hH with hHB | hH
        · have : s'.serve H = c := by rw [hHB]; exact Function.update_self _ _ _
          rw [this]
          by_contra hlt; push_neg at hlt
          exact hiB (Finset.mem_filter.2 ⟨hiw, hlt.le⟩)
        · rw [hserveH H hH]; exact hmin H hH i hiw
      disj := by
        intro G hG
        rcases Finset.mem_insert.1 hG with hGB | hG
        · rw [hGB]; exact Finset.disjoint_sdiff
        · exact (hE.disj G hG).mono_right Finset.sdiff_subset }
    obtain ⟨f, hf, hfc⟩ := ih _ hcard s' rfl hE'
    exact ⟨f, Relation.ReflTransGen.head hstep hf, hfc⟩

/-- GreedyCapture always has an output for a positive threshold. -/
theorem exists_gc (P : Problem Agent X) (N : Population Agent) (h : ℕ) (hh : 1 ≤ h) :
    ∃ groups serve, GreedyCapture P N h groups serve := by
  have hE : EInv P h { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } :=
    { delta_nonneg := le_rfl
      no_early := (inv_init P N h hh).no_early
      hits_far := by simp
      disj := by simp }
  obtain ⟨f, hf, hfc⟩ := exists_final P h hh _ _ rfl hE
  exact ⟨f.groups, f.serve, f, hf, hfc, rfl, rfl⟩

end GC

end DynamicPFClustering


-- ===== Solutions/DPF/Steps.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-! ### OpenAndDrop -/

theorem oad_card {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) : out.card = old.card := by
  rcases H with ⟨_, rfl⟩ | ⟨ho, d, hd, _, rfl⟩
  · rfl
  · rw [Finset.card_erase_of_mem hd, Finset.card_insert_of_notMem ho]; simp

theorem oad_mem {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) (c : X) (hc : c ∈ req) (hc' : c ∈ insert o old) :
    c ∈ out := by
  rcases H with ⟨ho, rfl⟩ | ⟨_, d, _, hdr, rfl⟩
  · rcases Finset.mem_insert.1 hc' with rfl | h
    · exact ho
    · exact h
  · exact Finset.mem_erase.2 ⟨fun e => hdr (e ▸ hc), hc'⟩

theorem oad_sub {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) : out ⊆ insert o old := by
  rcases H with ⟨_, rfl⟩ | ⟨_, d, _, _, rfl⟩
  · exact Finset.subset_insert _ _
  · exact Finset.erase_subset _ _

theorem oad_recourse {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) : (old \ out).card ≤ 1 ∧ (out \ old).card ≤ 1 := by
  rcases H with ⟨_, rfl⟩ | ⟨ho, d, hd, _, rfl⟩
  · simp
  · constructor
    · apply Finset.card_le_one.2
      intro a ha b hb
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_and, not_or] at ha hb
      have h1 : a = d := by by_contra hne; exact (ha.2 hne).2 ha.1
      have h2 : b = d := by by_contra hne; exact (hb.2 hne).2 hb.1
      rw [h1, h2]
    · apply Finset.card_le_one.2
      intro a ha b hb
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at ha hb
      have h1 : a = o := by rcases ha.1.2 with h | h; exact h; exact absurd h ha.2
      have h2 : b = o := by rcases hb.1.2 with h | h; exact h; exact absurd h hb.2
      rw [h1, h2]

theorem oad_feasible (P : Problem Agent X) {old : CenterSet X} {o : X} {req out : CenterSet X}
    (H : OpenAndDrop old o req out) (hold : ∀ c ∈ old, c ∈ P.feasible) (ho : o ∈ P.feasible) :
    ∀ c ∈ out, c ∈ P.feasible := by
  intro c hc
  rcases Finset.mem_insert.1 (oad_sub H hc) with rfl | h
  · exact ho
  · exact hold c h

theorem oad_exists (old : CenterSet X) (o : X) (req : CenterSet X) (k : ℕ)
    (hold : old.card = k) (hreq : req.card ≤ k) : ∃ out, OpenAndDrop old o req out := by
  by_cases ho : o ∈ old
  · exact ⟨old, Or.inl ⟨ho, rfl⟩⟩
  · have hc : req.card < (insert o old).card := by
      rw [Finset.card_insert_of_notMem ho]; omega
    obtain ⟨d, hd, hdr⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨_, Or.inr ⟨ho, d, hd, hdr, rfl⟩⟩

theorem recourse_two {C0 C1 C2 : CenterSet X}
    (h1 : (C0 \ C1).card ≤ 1 ∧ (C1 \ C0).card ≤ 1)
    (h2 : (C1 \ C2).card ≤ 1 ∧ (C2 \ C1).card ≤ 1) : RecourseAtMost 2 C0 C2 := by
  constructor
  · calc (C0 \ C2).card ≤ ((C0 \ C1) ∪ (C1 \ C2)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hx1 : x ∈ C1
          · exact Or.inr ⟨hx1, hx.2⟩
          · exact Or.inl ⟨hx.1, hx1⟩
      _ ≤ (C0 \ C1).card + (C1 \ C2).card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  · calc (C2 \ C0).card ≤ ((C2 \ C1) ∪ (C1 \ C0)).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
          by_cases hx1 : x ∈ C1
          · exact Or.inr ⟨hx1, hx.2⟩
          · exact Or.inl ⟨hx.1, hx1⟩
      _ ≤ (C2 \ C1).card + (C1 \ C0).card := Finset.card_union_le _ _
      _ ≤ 2 := by omega

theorem recourse_zero_one {C : CenterSet X} : (C \ C).card ≤ 1 ∧ (C \ C).card ≤ 1 := by simp

/-! ### Metric facts -/

theorem centers_close_of_not_disjoint (P : Problem Agent X) {G B : Group Agent}
    (h : ¬ Disjoint G B) :
    dist (P.ballCenter G) (P.ballCenter B) ≤ P.ballRadius G + P.ballRadius B := by
  obtain ⟨j, hjG, hjB⟩ := Finset.not_disjoint_iff.1 h
  calc dist (P.ballCenter G) (P.ballCenter B)
      ≤ dist (P.ballCenter G) (P.location j) + dist (P.location j) (P.ballCenter B) :=
        dist_triangle _ _ _
    _ ≤ P.ballRadius G + P.ballRadius B := by
        rw [dist_comm]; exact add_le_add (P.ball_contains G j hjG) (P.ball_contains B j hjB)

theorem localRadius_le (P : Problem Agent X) (W S : Population Agent) (h : ℕ) (a : Agent)
    (hS : S ⊆ W) (ha : a ∈ S) (hh : h ≤ S.card) :
    P.localRadius W h a ≤ P.ballRadius S :=
  P.localBall_minimal W h a S (hS ha) (hh.trans (Finset.card_le_card hS)) hS ha hh

theorem rb_le (P : Problem Agent X) (S : Group Agent) (y : X) (r : ℝ) (hS : S.Nonempty)
    (hy : y ∈ P.feasible) (hr : ∀ i ∈ S, dist (P.location i) y ≤ r) : P.ballRadius S ≤ r :=
  P.ball_minimal S y r hS hy hr

/-! ### Coverage -/

/-- `x` is covered at level `ρ` by a maintained group served at its true center. -/
def Cov (P : Problem Agent X) (K : ℝ) (s : DynamicState Agent X) (x : X) (ρ : ℝ) : Prop :=
  ∃ G ∈ s.groups, s.serve G = P.ballCenter G ∧
    dist x (P.ballCenter G) + K * P.ballRadius G ≤ ρ

/-- Serving centers are selected. -/
def SIC (s : DynamicState Agent X) : Prop := ∀ G ∈ s.groups, s.serve G ∈ s.centers

theorem Cov.center {P : Problem Agent X} {K : ℝ} {s : DynamicState Agent X} {x : X} {ρ : ℝ}
    (hK : 0 ≤ K) (hs : SIC s) (H : Cov P K s x ρ) : ∃ c ∈ s.centers, dist x c ≤ ρ := by
  obtain ⟨G, hG, hsv, hd⟩ := H
  refine ⟨P.ballCenter G, hsv ▸ hs G hG, ?_⟩
  have := mul_nonneg hK (P.ballRadius_nonneg G)
  linarith

theorem Cov.mono_rho {P : Problem Agent X} {K : ℝ} {s : DynamicState Agent X} {x : X}
    {ρ ρ' : ℝ} (H : Cov P K s x ρ) (hρ : ρ ≤ ρ') : Cov P K s x ρ' := by
  obtain ⟨G, hG, hsv, hd⟩ := H
  exact ⟨G, hG, hsv, hd.trans hρ⟩

/-- Monotonicity of a within-cycle transition. -/
structure Mono (P : Problem Agent X) (β : ℝ) (s s' : DynamicState Agent X) : Prop where
  keep : ∀ G ∈ s.groups, G ∈ s'.groups →
    s'.serve G = s.serve G ∨ s'.serve G = P.ballCenter G
  replace : ∀ G ∈ s.groups, G ∉ s'.groups → ∃ B ∈ s'.groups,
    s'.serve B = P.ballCenter B ∧ ¬ Disjoint G B ∧ β * P.ballRadius B < P.ballRadius G
  fresh : ∀ G ∈ s'.groups, G ∉ s.groups → s'.serve G = P.ballCenter G

/-- The chain constant `(β+1)/(β-1) = 1 + 2/(β-1)`. -/
def Kc (β : ℝ) : ℝ := (β + 1) / (β - 1)

theorem Kc_pos {β : ℝ} (hβ : 1 < β) : 0 < Kc β := by
  unfold Kc; apply div_pos <;> linarith

theorem Kc_one_lt {β : ℝ} (hβ : 1 < β) : 1 < Kc β := by
  unfold Kc; rw [lt_div_iff₀ (by linarith)]; linarith

theorem Kc_rel {β : ℝ} (hβ : 1 < β) : 1 + Kc β = β * (Kc β - 1) := by
  unfold Kc
  have : β - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Replacing a group by a much smaller intersecting group keeps coverage. -/
theorem cov_replace (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {G B : Group Agent}
    (hdis : ¬ Disjoint G B) (hr : β * P.ballRadius B < P.ballRadius G) (x : X) :
    dist x (P.ballCenter B) + Kc β * P.ballRadius B ≤
      dist x (P.ballCenter G) + Kc β * P.ballRadius G := by
  have h1 := centers_close_of_not_disjoint P hdis
  have h2 : dist x (P.ballCenter B) ≤ dist x (P.ballCenter G) +
      dist (P.ballCenter G) (P.ballCenter B) := dist_triangle _ _ _
  have hK := Kc_rel hβ
  have hK1 : 0 < Kc β - 1 := by linarith [Kc_one_lt hβ]
  have h3 : (1 + Kc β) * P.ballRadius B ≤ (Kc β - 1) * P.ballRadius G := by
    rw [hK]
    calc β * (Kc β - 1) * P.ballRadius B = (Kc β - 1) * (β * P.ballRadius B) := by ring
      _ ≤ (Kc β - 1) * P.ballRadius G := mul_le_mul_of_nonneg_left hr.le hK1.le
  nlinarith

theorem cov_mono (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {s s' : DynamicState Agent X}
    (hM : Mono P β s s') {x : X} {ρ : ℝ} (H : Cov P (Kc β) s x ρ) : Cov P (Kc β) s' x ρ := by
  obtain ⟨G, hG, hsv, hd⟩ := H
  by_cases hG' : G ∈ s'.groups
  · refine ⟨G, hG', ?_, hd⟩
    rcases hM.keep G hG hG' with h | h
    · rw [h, hsv]
    · exact h
  · obtain ⟨B, hB, hsB, hdis, hr⟩ := hM.replace G hG hG'
    exact ⟨B, hB, hsB, (cov_replace P hβ hdis hr x).trans hd⟩

/-- A group that is (still) present or has been replaced along a chain is covered at its own
level `Kc β * r_ball`. -/
theorem cov_self (P : Problem Agent X) {K : ℝ} {s : DynamicState Agent X} {G : Group Agent}
    (hG : G ∈ s.groups) (hs : s.serve G = P.ballCenter G) :
    Cov P K s (P.ballCenter G) (K * P.ballRadius G) :=
  ⟨G, hG, hs, by simp⟩

/-! ### The three within-cycle transitions -/

theorem vgu_unfold {P : Problem Agent X} {β : ℝ} {k : ℕ} {a : Agent}
    {s s' : DynamicState Agent X} (hV : ValidGroupUpdate P β k a s s') :
    IsInsertion s.population s'.population a ∧ s'.working = insert a s.working ∧
    s'.deleted = s.deleted ∧ s'.h = s.h ∧ s'.hOld = s.hOld ∧
    s'.resetGroups = s.resetGroups ∧
    ((s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)) = ∅ ∧
        s'.groups = insert (P.localBall s'.working s.h a) s.groups ∧
        s'.serve (P.localBall s'.working s.h a) = P.ballCenter (P.localBall s'.working s.h a) ∧
        (∀ G ∈ s.groups, s'.serve G = s.serve G) ∧
        OpenAndDrop s.centers (P.ballCenter (P.localBall s'.working s.h a))
          (servingCenters s'.serve s'.groups) s'.centers) ∨
     ((s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a))).Nonempty ∧
      ∃ Gstar ∈ s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)),
        (∀ G ∈ s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)),
          P.ballRadius Gstar ≤ P.ballRadius G) ∧
        ((β * P.localRadius s'.working s.h a < P.ballRadius Gstar ∧
            s'.groups = insert (P.localBall s'.working s.h a)
              (s.groups \ s.groups.filter (fun G => ¬ Disjoint G (P.localBall s'.working s.h a))) ∧
            s'.serve (P.localBall s'.working s.h a) =
              P.ballCenter (P.localBall s'.working s.h a) ∧
            (∀ G ∈ s.groups \ s.groups.filter
                (fun G => ¬ Disjoint G (P.localBall s'.working s.h a)),
              s'.serve G = s.serve G) ∧
            OpenAndDrop s.centers (P.ballCenter (P.localBall s'.working s.h a))
              (servingCenters s'.serve s'.groups) s'.centers) ∨
         (P.ballRadius Gstar ≤ β * P.localRadius s'.working s.h a ∧
            s'.groups = s.groups ∧ s'.serve Gstar = P.ballCenter Gstar ∧
            (∀ G ∈ s.groups, G ≠ Gstar → s'.serve G = s.serve G) ∧
            OpenAndDrop s.centers (P.ballCenter Gstar)
              (servingCenters s'.serve s'.groups) s'.centers)))) := hV

/-- Facts about a within-cycle step needed by all invariants. -/
structure InStep (P : Problem Agent X) (β : ℝ) (k : ℕ) (s s' : DynamicState Agent X) : Prop where
  mono : Mono P β s s'
  h_eq : s'.h = s.h
  hOld_eq : s'.hOld = s.hOld
  work_sup : s.working ⊆ s'.working
  rg_sub : s'.resetGroups ⊆ s.resetGroups
  rg_drop : ∀ G ∈ s.resetGroups, G ∉ s'.resetGroups → G ∈ s'.groups →
    s'.serve G = P.ballCenter G
  sic : SIC s → SIC s'
  centers : P.IsCenterSolution s.centers k → P.IsCenterSolution s'.centers k
  recourse : (s.centers \ s'.centers).card ≤ 1 ∧ (s'.centers \ s.centers).card ≤ 1

theorem sic_of_oad {s s' : DynamicState Agent X} {o : X}
    (H : OpenAndDrop s.centers o (servingCenters s'.serve s'.groups) s'.centers)
    (hmem : ∀ G ∈ s'.groups, s'.serve G = o ∨ s'.serve G ∈ s.centers) : SIC s' := by
  intro G hG
  apply oad_mem H
  · exact Finset.mem_image_of_mem _ hG
  · rcases hmem G hG with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem h

theorem centers_of_oad (P : Problem Agent X) {k : ℕ} {s s' : DynamicState Agent X} {o : X}
    {req : CenterSet X} (H : OpenAndDrop s.centers o req s'.centers) (ho : o ∈ P.feasible) :
    P.IsCenterSolution s.centers k → P.IsCenterSolution s'.centers k := by
  intro hC
  exact ⟨oad_feasible P H hC.1 ho, (oad_card H).trans hC.2⟩

theorem vgu_instep (P : Problem Agent X) {β : ℝ} {k : ℕ} {a : Agent}
    {s s' : DynamicState Agent X} (hV : ValidGroupUpdate P β k a s s') : InStep P β k s s' := by
  obtain ⟨_, hw, _, hh, hho, hrg, hcase⟩ := vgu_unfold hV
  set B := P.localBall s'.working s.h a with hB
  set ov := s.groups.filter (fun G => ¬ Disjoint G B) with hov
  have hwork : s.working ⊆ s'.working := by rw [hw]; exact Finset.subset_insert _ _
  rcases hcase with ⟨hov0, hg, hsB, hsG, hoad⟩ | ⟨hovne, Gs, hGs, hmin, hc⟩
  · -- B does not overlap
    have hBnot : ∀ G ∈ s.groups, G ≠ B → True := fun _ _ _ => trivial
    refine ⟨⟨?_, ?_, ?_⟩, hh, hho, hwork, by rw [hrg], ?_, ?_, ?_, oad_recourse hoad⟩
    · intro G hG _; exact Or.inl (hsG G hG)
    · intro G hG hG'; rw [hg] at hG'; exact absurd (Finset.mem_insert_of_mem hG) hG'
    · intro G hG hG'
      rw [hg] at hG
      rcases Finset.mem_insert.1 hG with rfl | h
      · exact hsB
      · exact absurd h hG'
    · intro G _ hG'; rw [hrg] at hG'; exact absurd ‹G ∈ s.resetGroups› hG'
    · intro hS
      apply sic_of_oad hoad
      intro G hG
      rw [hg] at hG
      rcases Finset.mem_insert.1 hG with rfl | h
      · exact Or.inl hsB
      · exact Or.inr (hsG G h ▸ hS G h)
    · exact centers_of_oad P hoad (P.ballCenter_feasible _)
  · obtain ⟨hGs_mem, hGs_dis⟩ := Finset.mem_filter.1 hGs
    rcases hc with ⟨hlt, hg, hsB, hsG, hoad⟩ | ⟨hle, hg, hsGs, hsG, hoad⟩
    · -- replace overlapping groups by B
      refine ⟨⟨?_, ?_, ?_⟩, hh, hho, hwork, by rw [hrg], ?_, ?_, ?_, oad_recourse hoad⟩
      · intro G hG hG'
        rw [hg] at hG'
        rcases Finset.mem_insert.1 hG' with rfl | h
        · exact Or.inr hsB
        · exact Or.inl (hsG G h)
      · intro G hG hG'
        have hGov : G ∈ ov := by
          by_contra hn
          exact hG' (by rw [hg]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hG, hn⟩))
        refine ⟨B, by rw [hg]; exact Finset.mem_insert_self _ _, hsB,
          (Finset.mem_filter.1 hGov).2, ?_⟩
        have := hmin G hGov
        unfold Problem.localRadius at hlt
        linarith
      · intro G hG hG'
        rw [hg] at hG
        rcases Finset.mem_insert.1 hG with rfl | h
        · exact hsB
        · exact absurd (Finset.mem_sdiff.1 h).1 hG'
      · intro G _ hG'; rw [hrg] at hG'; exact absurd ‹G ∈ s.resetGroups› hG'
      · intro hS
        apply sic_of_oad hoad
        intro G hG
        rw [hg] at hG
        rcases Finset.mem_insert.1 hG with rfl | h
        · exact Or.inl hsB
        · exact Or.inr (hsG G h ▸ hS G (Finset.mem_sdiff.1 h).1)
      · exact centers_of_oad P hoad (P.ballCenter_feasible _)
    · -- keep groups, open the true center of Gstar
      refine ⟨⟨?_, ?_, ?_⟩, hh, hho, hwork, by rw [hrg], ?_, ?_, ?_, oad_recourse hoad⟩
      · intro G hG _
        by_cases hGG : G = Gs
        · rw [hGG]; exact Or.inr hsGs
        · exact Or.inl (hsG G hG hGG)
      · intro G hG hG'; rw [hg] at hG'; exact absurd hG hG'
      · intro G hG hG'; rw [hg] at hG; exact absurd hG hG'
      · intro G _ hG'; rw [hrg] at hG'; exact absurd ‹G ∈ s.resetGroups› hG'
      · intro hS
        apply sic_of_oad hoad
        intro G hG
        rw [hg] at hG
        by_cases hGG : G = Gs
        · rw [hGG]; exact Or.inl hsGs
        · exact Or.inr (hsG G hG hGG ▸ hS G hG)
      · exact centers_of_oad P hoad (P.ballCenter_feasible _)

/-- Coverage of the inserted agent right after ValidGroupUpdate (proof of Lemma 5.6). -/
theorem vgu_cov (P : Problem Agent X) {β : ℝ} (hβ : 1 < β) {k : ℕ} {a : Agent}
    {s s' : DynamicState Agent X} (hV : ValidGroupUpdate P β k a s s')
    (hcard : s.h ≤ s'.working.card) :
    Cov P (Kc β) s' (P.location a)
      ((2 + β * (1 + Kc β)) * P.localRadius s'.working s.h a) := by
  obtain ⟨_, hw, _, _, _, _, hcase⟩ := vgu_unfold hV
  set B := P.localBall s'.working s.h a with hB
  set R := P.localRadius s'.working s.h a with hR
  have hRB : R = P.ballRadius B := rfl
  have haW : a ∈ s'.working := by rw [hw]; exact Finset.mem_insert_self _ _
  have haB : a ∈ B := P.localBall_mem _ _ _ haW hcard
  have hdaB : dist (P.location a) (P.ballCenter B) ≤ R := P.ball_contains B a haB
  have hR0 : 0 ≤ R := P.ballRadius_nonneg _
  have hK := Kc_pos hβ
  have hKB : (1 + Kc β) * R ≤ (2 + β * (1 + Kc β)) * R := by
    apply mul_le_mul_of_nonneg_right _ hR0
    nlinarith
  rcases hcase with ⟨_, hg, hsB, _, _⟩ | ⟨_, Gs, hGs, _, hc⟩
  · refine ⟨B, by rw [hg]; exact Finset.mem_insert_self _ _, hsB, ?_⟩
    rw [← hRB]; nlinarith
  · rcases hc with ⟨_, hg, hsB, _, _⟩ | ⟨hle, hg, hsGs, _, _⟩
    · refine ⟨B, by rw [hg]; exact Finset.mem_insert_self _ _, hsB, ?_⟩
      rw [← hRB]; nlinarith
    · obtain ⟨hGs_mem, hGs_dis⟩ := Finset.mem_filter.1 hGs
      refine ⟨Gs, by rw [hg]; exact hGs_mem, hsGs, ?_⟩
      obtain ⟨j, hjG, hjB⟩ := Finset.not_disjoint_iff.1 hGs_dis
      have h1 : dist (P.location a) (P.ballCenter Gs) ≤ R + R + P.ballRadius Gs := by
        calc dist (P.location a) (P.ballCenter Gs)
            ≤ dist (P.location a) (P.ballCenter B) + dist (P.ballCenter B) (P.location j) +
              dist (P.location j) (P.ballCenter Gs) := dist_triangle4 _ _ _ _
          _ ≤ R + R + P.ballRadius Gs := by
              gcongr
              · rw [dist_comm]; exact hRB ▸ P.ball_contains B j hjB
              · exact P.ball_contains Gs j hjG
      have h2 : (1 + Kc β) * P.ballRadius Gs ≤ (1 + Kc β) * (β * R) :=
        mul_le_mul_of_nonneg_left hle (by linarith)
      nlinarith

theorem bd_instep (P : Problem Agent X) {β : ℝ} {k : ℕ} {d : Agent}
    {s s' : DynamicState Agent X} (hD : BufferedDeletion d s s') : InStep P β k s s' := by
  obtain ⟨_, hw, _, hg, hrg, hc, hsv, hh, hho⟩ := hD
  refine ⟨⟨?_, ?_, ?_⟩, hh, hho, by rw [hw], by rw [hrg], ?_, ?_, ?_, ?_⟩
  · intro G _ _; exact Or.inl (by rw [hsv])
  · intro G hG hG'; rw [hg] at hG'; exact absurd hG hG'
  · intro G hG hG'; rw [hg] at hG; exact absurd hG hG'
  · intro G hG hG'; rw [hrg] at hG'; exact absurd hG hG'
  · intro hS G hG; rw [hc, hsv]; rw [hg] at hG; exact hS G hG
  · intro hC; rw [hc]; exact hC
  · rw [hc]; simp

theorem gr_instep (P : Problem Agent X) {β : ℝ} {k : ℕ}
    {s s' : DynamicState Agent X} (hG : GradualReplacement P s s') : InStep P β k s s' := by
  obtain ⟨_, _, _, hg, hh, hho, hcase⟩ := hG
  rcases hcase with ⟨_, rfl⟩ | ⟨G, hGm, hrg, hsG, hsH, hoad⟩
  · exact ⟨⟨fun _ _ _ => Or.inl rfl, fun _ hG hG' => absurd hG hG', fun _ hG hG' => absurd hG hG'⟩,
      rfl, rfl, le_rfl, le_rfl, fun _ _ h => absurd ‹_› h, id, id, by simp⟩
  · have hrgs : s'.resetGroups ⊆ s.resetGroups := by rw [hrg]; exact Finset.erase_subset _ _
    refine ⟨⟨?_, ?_, ?_⟩, hh, hho, by rw [‹s'.working = s.working›], hrgs, ?_, ?_, ?_,
      oad_recourse hoad⟩
    · intro H hH _
      by_cases hHG : H = G
      · rw [hHG]; exact Or.inr hsG
      · exact Or.inl (hsH H hH hHG)
    · intro H hH hH'; rw [hg] at hH'; exact absurd hH hH'
    · intro H hH hH'; rw [hg] at hH; exact absurd hH hH'
    · intro H _ hH' _
      rw [hrg] at hH'
      by_cases hHG : H = G
      · rw [hHG]; exact hsG
      · exact absurd (Finset.mem_erase.2 ⟨hHG, ‹H ∈ s.resetGroups›⟩) hH'
    · intro hS
      apply sic_of_oad hoad
      intro H hH
      rw [hg] at hH
      by_cases hHG : H = G
      · rw [hHG]; exact Or.inl hsG
      · exact Or.inr (hsH H hH hHG ▸ hS H hH)
    · exact centers_of_oad P hoad (P.ballCenter_feasible _)

end Dyn

end DynamicPFClustering


-- ===== Solutions/DPF/Exec.lean =====



noncomputable section
namespace DynamicPFClustering

namespace Dyn

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Validity of round `t` of an execution with first cycle `fc` (the body of `valid`). -/
def RoundOK (P : Problem Agent X) (β : ℝ) (k fc t : ℕ) (r : DynamicRound Agent X) : Prop :=
  if t < fc then
      r.updateKind = .insertion ∧ r.afterReset = r.before ∧
        ValidGroupUpdate P β k r.changedAgent r.before r.afterUpdate ∧ r.after = r.afterUpdate
  else IsDynamicRound P β k ((t - fc) % k = 0) r

/-- The update step of a regular round. -/
def UpdOK (P : Problem Agent X) (β : ℝ) (k : ℕ) (r : DynamicRound Agent X) : Prop :=
  (r.updateKind = .insertion ∧
      ValidGroupUpdate P β k r.changedAgent r.afterReset r.afterUpdate) ∨
   (r.updateKind = .deletion ∧
      BufferedDeletion r.changedAgent r.afterReset r.afterUpdate)

theorem round_cases {P : Problem Agent X} {β : ℝ} {k fc t : ℕ} {r : DynamicRound Agent X}
    (H : RoundOK P β k fc t r) :
    (t < fc ∧ r.updateKind = .insertion ∧ r.afterReset = r.before ∧
        ValidGroupUpdate P β k r.changedAgent r.before r.afterUpdate ∧ r.after = r.afterUpdate) ∨
    (fc ≤ t ∧ (t - fc) % k = 0 ∧ CycleReset P k r.before r.afterReset ∧ UpdOK P β k r ∧
        GradualReplacement P r.afterUpdate r.after) ∨
    (fc ≤ t ∧ (t - fc) % k ≠ 0 ∧ r.afterReset = r.before ∧ UpdOK P β k r ∧
        GradualReplacement P r.afterUpdate r.after) := by
  unfold RoundOK at H
  split_ifs at H with ht
  · exact Or.inl ⟨ht, H⟩
  · obtain ⟨hR, hU, hG⟩ := H
    rcases hR with ⟨hs, hc⟩ | ⟨hs, hc⟩
    · exact Or.inr (Or.inl ⟨by omega, hs, hc, hU, hG⟩)
    · exact Or.inr (Or.inr ⟨by omega, hs, hc, hU, hG⟩)

theorem upd_instep (P : Problem Agent X) {β : ℝ} {k : ℕ} {r : DynamicRound Agent X}
    (H : UpdOK P β k r) : InStep P β k r.afterReset r.afterUpdate := by
  rcases H with ⟨_, hV⟩ | ⟨_, hD⟩
  · exact vgu_instep P hV
  · exact bd_instep P hD

theorem instep_trivial (P : Problem Agent X) (β : ℝ) (k : ℕ) (s : DynamicState Agent X) :
    InStep P β k s s :=
  ⟨⟨fun _ _ _ => Or.inl rfl, fun _ hG hG' => absurd hG hG', fun _ hG hG' => absurd hG hG'⟩,
    rfl, rfl, le_rfl, le_rfl, fun _ _ h => absurd ‹_› h, id, id, by simp⟩

/-- Centers and recourse across one round. -/
theorem round_centers (P : Problem Agent X) {β : ℝ} {k fc t : ℕ} {r : DynamicRound Agent X}
    (H : RoundOK P β k fc t r) (hC : P.IsCenterSolution r.before.centers k) :
    P.IsCenterSolution r.after.centers k ∧ RecourseAtMost 2 r.before.centers r.after.centers := by
  rcases round_cases H with ⟨_, _, hR, hV, hA⟩ | ⟨_, _, hR, hU, hG⟩ | ⟨_, _, hR, hU, hG⟩
  · have St := vgu_instep P hV
    rw [hA]
    exact ⟨St.centers hC, recourse_two St.recourse (by simp)⟩
  · have S1 := upd_instep P hU
    have S2 : InStep P β k r.afterUpdate r.after := gr_instep P hG
    have hc : r.afterReset.centers = r.before.centers := hR.2.2.2.2.2.1
    rw [← hc] at hC ⊢
    exact ⟨S2.centers (S1.centers hC), recourse_two S1.recourse S2.recourse⟩
  · have S1 := upd_instep P hU
    have S2 : InStep P β k r.afterUpdate r.after := gr_instep P hG
    rw [hR] at S1
    exact ⟨S2.centers (S1.centers hC), recourse_two S1.recourse S2.recourse⟩

theorem exec_roundOK {P : Problem Agent X} {mode : DynamicMode} {k : ℕ}
    (E : DynamicExecution P mode k) (t : ℕ) :
    RoundOK P E.beta k E.firstCycle t (E.round t) := E.valid t

theorem init_centers {P : Problem Agent X} {k : ℕ} {s : DynamicState Agent X}
    (H : IsDynamicInitialization P k s) : P.IsCenterSolution s.centers k := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := H
  exact h

theorem exec_centers {P : Problem Agent X} {mode : DynamicMode} {k : ℕ}
    (E : DynamicExecution P mode k) :
    ∀ t, P.IsCenterSolution (E.round t).before.centers k ∧
      P.IsCenterSolution (E.round t).after.centers k ∧
      RecourseAtMost 2 (E.round t).before.centers (E.round t).after.centers := by
  intro t
  induction t with
  | zero =>
    have h0 := init_centers E.initial
    exact ⟨h0, round_centers P (exec_roundOK E 0) h0⟩
  | succ n ih =>
    have h1 : P.IsCenterSolution (E.round (n+1)).before.centers k := by
      rw [E.continuous n]; exact ih.2.1
    exact ⟨h1, round_centers P (exec_roundOK E (n+1)) h1⟩

end Dyn

end DynamicPFClustering


open DynamicPFClustering in
theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {mode : DynamicMode} {k : ℕ} (run : DynamicExecution P mode k) :
    (run.round 0).before.centers.card = k ∧ ∀ t, (run.round t).after.centers.card = k :=
  ⟨(Dyn.exec_centers run 0).1.2, fun t => (Dyn.exec_centers run t).2.1.2⟩
