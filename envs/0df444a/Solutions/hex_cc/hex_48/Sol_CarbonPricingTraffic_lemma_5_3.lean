-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:45:57.714515+00:00
-- url     : https://prove2.me/submissions/e93703dd-2d8c-4679-a8be-10b77f1f2603

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Theorems.hex_53.hex_c2.Thm_CarbonPricingTraffic_lemma_5_1

namespace CarbonPricingTraffic.L51

open PANetwork

variable (N : PANetwork)

theorem walkNodes_eq (v : Fin N.nV) (l : List (Fin N.nE)) : N.walkNodes v l = v :: l.map N.head := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih => simp [PANetwork.walkNodes, ih]

theorem isWalk_append (l1 l2 : List (Fin N.nE)) (v w : Fin N.nV) :
    N.IsWalk v (l1 ++ l2) w ↔ ∃ u, N.IsWalk v l1 u ∧ N.IsWalk u l2 w := by
  induction l1 generalizing v with
  | nil => simp [PANetwork.IsWalk]
  | cons e l ih =>
    simp only [List.cons_append, PANetwork.IsWalk, ih]
    constructor
    · rintro ⟨h1, u, h2, h3⟩; exact ⟨u, ⟨h1, h2⟩, h3⟩
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩; exact ⟨h1, u, h2, h3⟩

theorem walkNodes_append (v : Fin N.nV) (l1 l2 : List (Fin N.nE)) :
    N.walkNodes v (l1 ++ l2) = N.walkNodes v l1 ++ l2.map N.head := by
  simp [walkNodes_eq]

theorem tail_mem_walkNodes {u w : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk u l w)
    {e : Fin N.nE} (he : e ∈ l) : N.tail e ∈ N.walkNodes u l := by
  induction l generalizing u with
  | nil => simp at he
  | cons f l ih =>
    obtain ⟨h1, h2⟩ := hw
    rcases List.mem_cons.1 he with rfl | he
    · simp [PANetwork.walkNodes, h1]
    · simp only [PANetwork.walkNodes, List.mem_cons]; exact Or.inr (ih h2 he)

theorem split_at_node {a b u : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk a l b)
    (hu : u ∈ N.walkNodes a l) :
    ∃ l1 l2, l = l1 ++ l2 ∧ N.IsWalk u l2 b ∧ ∃ L1, N.walkNodes a l = L1 ++ N.walkNodes u l2 := by
  induction l generalizing a with
  | nil =>
    simp only [PANetwork.walkNodes, List.mem_singleton] at hu
    subst hu; exact ⟨[], [], rfl, hw, [], rfl⟩
  | cons e l ih =>
    by_cases hua : u = a
    · subst hua; exact ⟨[], e :: l, rfl, hw, [], rfl⟩
    · obtain ⟨h1, h2⟩ := hw
      simp only [PANetwork.walkNodes, List.mem_cons, hua, false_or] at hu
      obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := ih h2 hu
      exact ⟨e :: l1, l2, rfl, hw2, a :: L1, by simp [PANetwork.walkNodes, hL]⟩

theorem nodup_of_walkNodes {v : Fin N.nV} {l : List (Fin N.nE)} (h : (N.walkNodes v l).Nodup) :
    l.Nodup := by
  rw [walkNodes_eq] at h
  exact (List.nodup_cons.1 h).2.of_map _

/-- Every walk contains (as a sublist) a simple path between the same nodes. -/
theorem shortcut : ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
    ∃ q : N.SPathBetween v w, q.1.Sublist l := by
  intro l
  induction l with
  | nil =>
    intro v w hw
    exact ⟨⟨[], List.nodup_nil, hw, by simp [PANetwork.walkNodes]⟩, List.Sublist.refl _⟩
  | cons e l ih =>
    intro v w hw
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨⟨q, hqn, hqw, hqv⟩, hsub⟩ := ih _ _ h2
    by_cases hv : v ∈ N.walkNodes (N.head e) q
    · obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := split_at_node N hqw hv
      refine ⟨⟨l2, hqn.sublist (List.sublist_append_right _ _), hw2, ?_⟩, ?_⟩
      · rw [hL] at hqv; exact hqv.of_append_right
      · exact ((List.sublist_append_right _ _).trans hsub).trans (List.sublist_cons_self _ _)
    · refine ⟨⟨e :: q, ?_, ⟨h1, hqw⟩, ?_⟩, hsub.cons_cons e⟩
      · refine List.nodup_cons.2 ⟨fun he => hv ?_, hqn⟩
        rw [← h1]; exact tail_mem_walkNodes N hqw he
      · simp only [PANetwork.walkNodes]; exact List.nodup_cons.2 ⟨hv, hqv⟩

/-- Telescoping along a walk. -/
theorem telescope (π : Fin N.nV → ℝ) : ∀ (l : List (Fin N.nE)) (a b : Fin N.nV), N.IsWalk a l b →
    (l.map fun e => π (N.head e) - π (N.tail e)).sum = π b - π a := by
  intro l
  induction l with
  | nil => intro a b h; simp only [PANetwork.IsWalk] at h; subst h; simp
  | cons e l ih =>
    intro a b h
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.sum_cons, ih _ _ h2, h1]; ring

end CarbonPricingTraffic.L51
namespace CarbonPricingTraffic.L51

open PANetwork

variable {N : PANetwork}

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sublist_sum_le {α : Type} {l1 l2 : List α} (hs : l1.Sublist l2) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : (l1.map f).sum ≤ (l2.map f).sum := by
  induction hs with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hf a]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem pricedCost_eq (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

theorem ceFlow_nonneg (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (i : Fin N.nI) (e : Fin N.nE) : 0 ≤ N.ceFlow x (i, e) :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [hx.1 _, le_refl _]

theorem ceFlow_pos_of_used (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    {i : Fin N.nI} {p : N.SPath i} (hp : 0 < x ⟨i, p⟩) {e : Fin N.nE} (he : e ∈ p.1) :
    0 < N.ceFlow x (i, e) := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun q : N.SPath i =>
    if e ∈ q.1 then x ⟨i, q⟩ else 0) (fun q _ => by
      split_ifs; exacts [hx.1 _, le_refl _]) (Finset.mem_univ p))
  simp [he, hp]

theorem used_of_ceFlow_pos {x : N.PFlow} {i : Fin N.nI} {e : Fin N.nE}
    (h : 0 < N.ceFlow x (i, e)) : ∃ p : N.SPath i, e ∈ p.1 ∧ 0 < x ⟨i, p⟩ := by
  by_contra hne
  push Not at hne
  have : N.ceFlow x (i, e) ≤ 0 := Finset.sum_nonpos fun p _ => by
    split_ifs with he; exacts [hne p he, le_refl _]
  linarith

end CarbonPricingTraffic.L51

namespace CarbonPricingTraffic.L53

open PANetwork

variable {N : PANetwork}

/-- The active part at load `z`, characterised by the breakpoints around `z`. -/
theorem piece_eq (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k) : N.piece e z = m := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  apply Fin.ext
  simp only [PANetwork.piece]
  have hfil : (Finset.univ.filter fun k : Fin N.K => N.bp e k ≤ z) =
      Finset.univ.filter fun k : Fin N.K => k.val < m.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_contra hlt; push Not at hlt
      have hmK : m.val < N.K := lt_of_le_of_lt hlt k.2
      have := hhi ⟨m.val, hmK⟩ rfl
      have hle : N.bp e ⟨m.val, hmK⟩ ≤ N.bp e k := hmono.monotone (Fin.mk_le_mk.2 hlt |>.trans (le_of_eq rfl))
      linarith
    · intro hk
      have hm1 : m.val - 1 < N.K := by omega
      have := hlo ⟨m.val - 1, hm1⟩ (by simp; omega)
      exact (hmono.monotone (show k ≤ ⟨m.val - 1, hm1⟩ from Fin.mk_le_mk.2 (by omega) |>.trans le_rfl)).trans this
  rw [hfil, Fin.card_filter_val_lt]
  exact min_eq_right (by omega)

/-- `piece e z` satisfies the breakpoint bounds. -/
theorem piece_bounds (hN : N.WellFormed) (e : Fin N.nE) (z : ℝ) :
    (∀ k : Fin N.K, k.val + 1 = (N.piece e z).val → N.bp e k ≤ z) ∧
    (∀ k : Fin N.K, k.val = (N.piece e z).val → z < N.bp e k) := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  constructor
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z) ⊆
        Finset.univ.filter fun k' : Fin N.K => k'.val < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      by_contra hge; push Not at hge
      have := hmono.monotone (Fin.mk_le_mk.2 hge : k ≤ k'); linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    omega
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => k'.val < k.val + 1) ⊆
        Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (hmono.monotone (Fin.mk_le_mk.2 (by omega) : k' ≤ k)).trans hlt
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    have := k.2
    omega

/-- On the closed part `[σ_{e,m}, σ_{e,m+1}]`, the travel time is the affine part `m`
(continuity at the right breakpoint). -/
theorem travelCost_on_part (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hz : 0 ≤ z) (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z ≤ N.bp e k) :
    N.travelCost e z = N.slope e m * z + N.offset e m := by
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  by_cases hlt : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k
  · simp only [PANetwork.travelCost, piece_eq hN e m z hlo hlt]
  push Not at hlt
  obtain ⟨k, hkm, hk⟩ := hlt
  have hzs : z = N.bp e k := le_antisymm (hhi k hkm) hk
  -- a left neighbourhood of `σ = z` on which the active part is `m`
  obtain ⟨a, ha0, haz, hpiece⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < z ∧
      ∀ y ∈ Set.Ico a z, N.piece e y = m := by
    by_cases hm0 : m.val = 0
    · refine ⟨0, le_refl _, hzs ▸ hN.2.2.1 e k, fun y hy => piece_eq hN e m y
        (fun k' hk' => by omega) (fun k' hk' => ?_)⟩
      have : k' = k := Fin.ext (by omega)
      subst this; rw [← hzs]; exact hy.2
    · have hm1 : m.val - 1 < N.K := by omega
      refine ⟨N.bp e ⟨m.val - 1, hm1⟩, (hN.2.2.1 e _).le,
        hzs ▸ hmono (Fin.mk_lt_mk.2 (by omega)), fun y hy => piece_eq hN e m y
        (fun k' hk' => ?_) (fun k' hk' => ?_)⟩
      · have : k' = ⟨m.val - 1, hm1⟩ := Fin.ext (by simp; omega)
        subst this; exact hy.1
      · have : k' = k := Fin.ext (by omega)
        subst this; rw [← hzs]; exact hy.2
  have hcont : ContinuousWithinAt (N.travelCost e) (Set.Ico a z) z :=
    ((hN.2.2.2.2.2.2.1 e) z hz).mono (fun y hy => ha0.trans hy.1)
  have hcl : z ∈ closure (Set.Ico a z) := by rw [closure_Ico haz.ne]; exact ⟨haz.le, le_rfl⟩
  have : (nhdsWithin z (Set.Ico a z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.travelCost e z)) := by
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [PANetwork.travelCost, hpiece y hy]
  have h2 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.slope e m * z + N.offset e m)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt.tendsto
  exact tendsto_nhds_unique h1 h2

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.L53

open PANetwork CarbonPricingTraffic.L51

variable {N : PANetwork}

section SP

variable (hN : N.WellFormed) {t : ℝ} (ht : 0 ≤ t) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)

include hN ht hx in
theorem wt_nonneg (e : Fin N.nE) : 0 ≤ N.edgeCost e t (N.load x e) := by
  have hload : 0 ≤ N.load x e :=
    Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx.1 _, le_refl _]
  exact add_nonneg (hN.2.2.2.2.2.2.2.2 e _ hload) (mul_nonneg (hN.2.2.2.2.2.1 e) ht)

theorem dist_le (i : Fin N.nI) (v : Fin N.nV) (q : N.SPathBetween (N.src i) v) :
    N.dist x t i v ≤ (q.1.map fun e => N.edgeCost e t (N.load x e)).sum :=
  ciInf_le (Finite.bddBelow_range _) q

theorem le_dist (i : Fin N.nI) (v : Fin N.nV) (hv : Nonempty (N.SPathBetween (N.src i) v))
    (c : ℝ) (h : ∀ q : N.SPathBetween (N.src i) v,
      c ≤ (q.1.map fun e => N.edgeCost e t (N.load x e)).sum) : c ≤ N.dist x t i v :=
  le_ciInf h

theorem dist_att (i : Fin N.nI) (v : Fin N.nV) (hv : Nonempty (N.SPathBetween (N.src i) v)) :
    ∃ q : N.SPathBetween (N.src i) v,
      N.dist x t i v = (q.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite
    (f := fun q : N.SPathBetween (N.src i) v => (q.1.map fun e => N.edgeCost e t (N.load x e)).sum)
  exact ⟨q, hq.symm⟩

include hN ht hx in
/-- Relaxation: `ϕ_{i,w} ≤ ϕ_{i,v} + c^λ_e(x_e)` for `e = vw` with `v` reachable. -/
theorem dist_relax (i : Fin N.nI) (e : Fin N.nE)
    (he : Nonempty (N.SPathBetween (N.src i) (N.tail e))) :
    Nonempty (N.SPathBetween (N.src i) (N.head e)) ∧
      N.dist x t i (N.head e) ≤ N.dist x t i (N.tail e) + N.edgeCost e t (N.load x e) := by
  obtain ⟨q, hq⟩ := dist_att i _ he
  have hw : N.IsWalk (N.src i) (q.1 ++ [e]) (N.head e) :=
    (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, rfl, rfl⟩
  obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
  refine ⟨⟨r⟩, (dist_le i _ r).trans ?_⟩
  have := sublist_sum_le hr _ (wt_nonneg hN ht hx)
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] at this
  linarith

include hN ht hx in
/-- Edges of a used path are tight for the shortest-path potentials. -/
theorem dist_used (hwe : ∀ (i : Fin N.nI) (p q : N.SPath i), 0 < x ⟨i, p⟩ →
      (p.1.map fun e => N.edgeCost e t (N.load x e)).sum ≤
        (q.1.map fun e => N.edgeCost e t (N.load x e)).sum)
    (i : Fin N.nI) (p : N.SPath i) (e : Fin N.nE) (hp : 0 < x ⟨i, p⟩) (he : e ∈ p.1) :
    Nonempty (N.SPathBetween (N.src i) (N.tail e)) ∧
      N.dist x t i (N.head e) - N.dist x t i (N.tail e) = N.edgeCost e t (N.load x e) := by
  set wt : Fin N.nE → ℝ := fun e => N.edgeCost e t (N.load x e) with hwtdef
  have hwt := wt_nonneg hN ht hx
  obtain ⟨p1, p2, hsplit⟩ := List.append_of_mem he
  obtain ⟨hpn, hpw, hpv⟩ := p.2
  rw [hsplit] at hpn hpw hpv
  obtain ⟨u, hw1, hu, hw2⟩ := (isWalk_append N _ _ _ _).1 hpw
  subst hu
  have hpv1 := hpv; rw [walkNodes_append] at hpv1
  let hq1 : N.SPathBetween (N.src i) (N.tail e) :=
    ⟨p1, hpn.sublist (List.sublist_append_left _ _), hw1, hpv1.of_append_left⟩
  have hpv2 := hpv
  rw [show p1 ++ e :: p2 = (p1 ++ [e]) ++ p2 by simp, walkNodes_append] at hpv2
  let hq2 : N.SPathBetween (N.src i) (N.head e) :=
    ⟨p1 ++ [e], hpn.sublist (by simp), (isWalk_append N _ _ _ _).2 ⟨_, hw1, rfl, rfl⟩,
      hpv2.of_append_left⟩
  have hcp : (p.1.map wt).sum = (p1.map wt).sum + wt e + (p2.map wt).sum := by
    rw [hsplit]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  have hmin : ∀ r : N.SPath i, (p.1.map wt).sum ≤ (r.1.map wt).sum := fun r => hwe i p r hp
  have h1 : N.dist x t i (N.tail e) = (p1.map wt).sum := by
    refine le_antisymm (dist_le i _ hq1) (le_dist i _ ⟨hq1⟩ _ fun q => ?_)
    have hw : N.IsWalk (N.src i) (q.1 ++ e :: p2) (N.snk i) :=
      (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, rfl, hw2⟩
    obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
    have := sublist_sum_le hr wt hwt
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at this
    have := hmin r; linarith
  have h2 : N.dist x t i (N.head e) = (p1.map wt).sum + wt e := by
    refine le_antisymm ((dist_le i _ hq2).trans (le_of_eq (by
      show ((p1 ++ [e]).map wt).sum = _; simp))) (le_dist i _ ⟨hq2⟩ _ fun q => ?_)
    have hw : N.IsWalk (N.src i) (q.1 ++ p2) (N.snk i) :=
      (isWalk_append N _ _ _ _).2 ⟨_, q.2.2.1, hw2⟩
    obtain ⟨r, hr⟩ := shortcut N _ _ _ hw
    have := sublist_sum_le hr wt hwt
    simp only [List.map_append, List.sum_append] at this
    have := hmin r; linarith
  exact ⟨⟨hq1⟩, by rw [h1, h2]; ring⟩

end SP

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.L53

open PANetwork

variable (N : PANetwork)

abbrev Sp : Type := N.PFlow × (Fin N.nI → Fin N.nV → ℝ) × ℝ

def xL (ip : Σ i : Fin N.nI, N.SPath i) : Sp N →ₗ[ℝ] ℝ :=
  (LinearMap.proj ip).comp (LinearMap.fst ℝ _ _)

def πL (i : Fin N.nI) (v : Fin N.nV) : Sp N →ₗ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N.nV => ℝ) v).comp
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin N.nI => Fin N.nV → ℝ) i).comp
      ((LinearMap.fst ℝ (Fin N.nI → Fin N.nV → ℝ) ℝ).comp (LinearMap.snd ℝ N.PFlow _)))

def tL : Sp N →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

noncomputable def loadL (e : Fin N.nE) : Sp N →ₗ[ℝ] ℝ :=
  ∑ ip : (Σ i : Fin N.nI, N.SPath i), (if e ∈ ip.2.1 then (1 : ℝ) else 0) • xL N ip

noncomputable def ceL (i : Fin N.nI) (e : Fin N.nE) : Sp N →ₗ[ℝ] ℝ :=
  ∑ p : N.SPath i, (if e ∈ p.1 then (1 : ℝ) else 0) • xL N ⟨i, p⟩

noncomputable def demL (i : Fin N.nI) : Sp N →ₗ[ℝ] ℝ := ∑ p : N.SPath i, xL N ⟨i, p⟩

noncomputable def tightL (i : Fin N.nI) (e : Fin N.nE) (m : Fin (N.K + 1)) : Sp N →ₗ[ℝ] ℝ :=
  πL N i (N.head e) - πL N i (N.tail e) - N.slope e m • loadL N e - N.ext e • tL N

variable {N}

@[simp] theorem xL_apply (ip) (z : Sp N) : xL N ip z = z.1 ip := rfl
@[simp] theorem πL_apply (i v) (z : Sp N) : πL N i v z = z.2.1 i v := rfl
@[simp] theorem tL_apply (z : Sp N) : tL N z = z.2.2 := rfl

@[simp] theorem loadL_apply (e) (z : Sp N) : loadL N e z = N.load z.1 e := by
  simp only [loadL, LinearMap.sum_apply, LinearMap.smul_apply, xL_apply,
    smul_eq_mul, PANetwork.load, ite_mul, one_mul, zero_mul]

@[simp] theorem ceL_apply (i e) (z : Sp N) : ceL N i e z = N.ceFlow z.1 (i, e) := by
  simp only [ceL, LinearMap.sum_apply, LinearMap.smul_apply, xL_apply,
    smul_eq_mul, PANetwork.ceFlow, ite_mul, one_mul, zero_mul]

@[simp] theorem demL_apply (i) (z : Sp N) : demL N i z = ∑ p : N.SPath i, z.1 ⟨i, p⟩ := by
  simp only [demL, LinearMap.sum_apply, xL_apply]

@[simp] theorem tightL_apply (i e m) (z : Sp N) : tightL N i e m z =
    z.2.1 i (N.head e) - z.2.1 i (N.tail e) - N.slope e m * N.load z.1 e - N.ext e * z.2.2 := by
  simp [tightL]

/-- `±f`. -/
def pm (s : Bool) (f : Sp N →ₗ[ℝ] ℝ) : Sp N →ₗ[ℝ] ℝ := if s then f else -f
def pmr (s : Bool) (r : ℝ) : ℝ := if s then r else -r

theorem pm_iff (f : Sp N →ₗ[ℝ] ℝ) (r : ℝ) (z : Sp N) :
    (∀ s, pm s f z ≤ pmr s r) ↔ f z = r := by
  constructor
  · intro h
    have h1 := h true; have h2 := h false
    simp only [pm, pmr, if_true, Bool.false_eq_true, if_false, LinearMap.neg_apply] at h1 h2
    linarith
  · intro h s; cases s <;> simp [pm, pmr, h]

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.L53

open PANetwork

variable {N : PANetwork}

/-- The linear description of `P(S)`, with the cost written via the active part `ℓ_e`. -/
def Lin (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1))
    (z : Sp N) : Prop :=
  (∀ ip, 0 ≤ z.1 ip) ∧ (∀ i, ∑ p : N.SPath i, z.1 ⟨i, p⟩ = N.dem i) ∧ 0 ≤ z.2.2 ∧
  (∀ ie ∈ S, tightL N ie.1 ie.2 (ℓ ie.2) z = N.offset ie.2 (ℓ ie.2)) ∧
  (∀ ie ∉ S, tightL N ie.1 ie.2 (ℓ ie.2) z ≤ N.offset ie.2 (ℓ ie.2)) ∧
  (∀ ie ∉ S, N.ceFlow z.1 ie = 0) ∧
  ∀ e, (∀ k : Fin N.K, k.val + 1 = (ℓ e).val → N.bp e k ≤ N.load z.1 e) ∧
    (∀ k : Fin N.K, k.val = (ℓ e).val → N.load z.1 e ≤ N.bp e k)

theorem load_nonneg {x : N.PFlow} (hx : ∀ ip, 0 ≤ x ip) (e : Fin N.nE) : 0 ≤ N.load x e :=
  Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx _, le_refl _]

theorem mem_statePoly_iff (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) (z : Sp N) : z ∈ N.statePoly hN S ℓ ↔ Lin hN S ℓ z := by
  obtain ⟨x, π, t⟩ := z
  have key : ∀ (hx : ∀ ip, 0 ≤ x ip) (e : Fin N.nE),
      (∀ k : Fin N.K, k.val + 1 = (ℓ e).val → N.bp e k ≤ N.load x e) →
      (∀ k : Fin N.K, k.val = (ℓ e).val → N.load x e ≤ N.bp e k) → ∀ i,
      π i (N.head e) - π i (N.tail e) - N.edgeCost e t (N.load x e) =
        tightL N i e (ℓ e) (x, π, t) - N.offset e (ℓ e) := by
    intro hx e hlo hhi i
    rw [tightL_apply, PANetwork.edgeCost,
      travelCost_on_part hN e (ℓ e) _ (load_nonneg hx e) hlo hhi]
    ring
  constructor
  · rintro ⟨⟨hx0, hxd⟩, ht, hS, hnS, hce, hbp⟩
    refine ⟨hx0, hxd, ht, fun ie hie => ?_, fun ie hie => ?_, hce, hbp⟩
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hS ie hie; linarith
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hnS ie hie; linarith
  · rintro ⟨hx0, hxd, ht, hS, hnS, hce, hbp⟩
    refine ⟨⟨hx0, hxd⟩, ht, fun ie hie => ?_, fun ie hie => ?_, hce, hbp⟩
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hS ie hie; linarith
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hnS ie hie; linarith

end CarbonPricingTraffic.L53

open CarbonPricingTraffic CarbonPricingTraffic.L53 CarbonPricingTraffic.L51 PANetwork in
theorem solution (N : PANetwork) (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) :
    (∃ (ι : Type) (_ : Fintype ι)
        (A : ι → (N.PFlow × (Fin N.nI → Fin N.nV → ℝ) × ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ),
        N.statePoly hN S ℓ = {z | ∀ k, A k z ≤ b k}) ∧
    (∀ x π t, (x, π, t) ∈ N.statePoly hN S ℓ →
        x ∈ N.WEq hN t ∧ ∀ i e,
          (0 < N.ceFlow x (i, e) → N.edgeCost e t (N.load x e) = π i (N.head e) - π i (N.tail e)) ∧
          (N.ceFlow x (i, e) = 0 → π i (N.head e) - π i (N.tail e) ≤ N.edgeCost e t (N.load x e))) ∧
    (∀ t, 0 ≤ t → ∀ x ∈ N.WEq hN t, ∃ π : Fin N.nI → Fin N.nV → ℝ,
        (∀ i v, Nonempty (N.SPathBetween (N.src i) v) → π i v = N.dist x t i v) ∧
        (x, π, t) ∈ N.statePoly hN (N.activeSupport x t) (N.activeParts x)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- statement 1: `P(S)` is a polyhedron
    let ι := (Σ i : Fin N.nI, N.SPath i) ⊕ (Fin N.nI × Bool) ⊕ Unit ⊕
      (Fin N.nI × Fin N.nE × Bool) ⊕ (Fin N.nI × Fin N.nE × Bool) ⊕ (Fin N.nE × Fin N.K × Bool)
    let A : ι → Sp N →ₗ[ℝ] ℝ :=
      Sum.elim (fun ip => -xL N ip) <| Sum.elim (fun is => pm is.2 (demL N is.1)) <|
      Sum.elim (fun _ => -tL N) <|
      Sum.elim (fun ies => if (ies.1, ies.2.1) ∈ S then pm ies.2.2 (tightL N ies.1 ies.2.1 (ℓ ies.2.1))
        else if ies.2.2 then tightL N ies.1 ies.2.1 (ℓ ies.2.1) else 0) <|
      Sum.elim (fun ies => if (ies.1, ies.2.1) ∈ S then 0 else pm ies.2.2 (ceL N ies.1 ies.2.1)) <|
      fun eks => if eks.2.2 then (if eks.2.1.val + 1 = (ℓ eks.1).val then -loadL N eks.1 else 0)
        else (if eks.2.1.val = (ℓ eks.1).val then loadL N eks.1 else 0)
    let b : ι → ℝ :=
      Sum.elim (fun _ => 0) <| Sum.elim (fun is => pmr is.2 (N.dem is.1)) <|
      Sum.elim (fun _ => 0) <|
      Sum.elim (fun ies => if (ies.1, ies.2.1) ∈ S then pmr ies.2.2 (N.offset ies.2.1 (ℓ ies.2.1))
        else if ies.2.2 then N.offset ies.2.1 (ℓ ies.2.1) else 0) <|
      Sum.elim (fun _ => 0) <|
      fun eks => if eks.2.2 then (if eks.2.1.val + 1 = (ℓ eks.1).val then -N.bp eks.1 eks.2.1 else 0)
        else (if eks.2.1.val = (ℓ eks.1).val then N.bp eks.1 eks.2.1 else 0)
    refine ⟨ι, inferInstance, A, b, ?_⟩
    ext z
    rw [Set.mem_setOf_eq, mem_statePoly_iff hN S ℓ z]
    constructor
    · rintro ⟨hx0, hxd, ht, hS, hnS, hce, hbp⟩ k
      rcases k with ip | ⟨i, s⟩ | u | ⟨i, e, s⟩ | ⟨i, e, s⟩ | ⟨e, k, s⟩
      · simp only [A, b, Sum.elim_inl, LinearMap.neg_apply, xL_apply]; linarith [hx0 ip]
      · simp only [A, b, Sum.elim_inl, Sum.elim_inr]
        exact (pm_iff _ _ _).2 (by rw [demL_apply]; exact hxd i) s
      · simp only [A, b, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, tL_apply]; linarith
      · simp only [A, b, Sum.elim_inl, Sum.elim_inr]
        by_cases hie : (i, e) ∈ S
        · simp only [if_pos hie]; exact (pm_iff _ _ _).2 (hS _ hie) s
        · simp only [if_neg hie]; cases s
          · simp
          · simpa using hnS _ hie
      · simp only [A, b, Sum.elim_inl, Sum.elim_inr]
        by_cases hie : (i, e) ∈ S
        · simp [if_pos hie]
        · simp only [if_neg hie]
          have h0 : ceL N i e z = 0 := by rw [ceL_apply]; exact hce (i, e) hie
          have := (pm_iff (ceL N i e) 0 z).2 h0 s
          simpa [pmr] using this
      · simp only [A, b, Sum.elim_inr]
        cases s
        · simp only [Bool.false_eq_true, if_false]
          split_ifs with hk
          · rw [loadL_apply]; exact (hbp e).2 k hk
          · simp
        · simp only [if_true]
          split_ifs with hk
          · rw [LinearMap.neg_apply, loadL_apply]; linarith [(hbp e).1 k hk]
          · simp
    · intro h
      refine ⟨fun ip => ?_, fun i => ?_, ?_, fun ie hie => ?_, fun ie hie => ?_, fun ie hie => ?_,
        fun e => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
      · have := h (Sum.inl ip)
        simp only [A, b, Sum.elim_inl, LinearMap.neg_apply, xL_apply] at this; linarith
      · rw [← demL_apply]
        exact (pm_iff _ _ _).1 fun s => h (Sum.inr (Sum.inl (i, s)))
      · have := h (Sum.inr (Sum.inr (Sum.inl ())))
        simp only [A, b, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply, tL_apply] at this
        linarith
      · refine (pm_iff _ _ _).1 fun s => ?_
        have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ie.1, ie.2, s)))))
        simpa only [A, b, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta, if_pos hie] using this
      · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ie.1, ie.2, true)))))
        simpa only [A, b, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta, if_neg hie, if_true] using this
      · rw [← ceL_apply]
        refine (pm_iff _ 0 _).1 fun s => ?_
        have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ie.1, ie.2, s))))))
        simp only [A, b, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta, if_neg hie] at this
        cases s <;> simpa [pmr] using this
      · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, k, true))))))
        simp only [A, b, Sum.elim_inr, if_true, if_pos hk, LinearMap.neg_apply, loadL_apply] at this
        linarith
      · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, k, false))))))
        simpa only [A, b, Sum.elim_inr, Bool.false_eq_true, if_false, if_pos hk, loadL_apply]
          using this
  · -- statement 2: points of `P(S)` are equilibria with optimal potentials
    rintro x π t hz
    obtain ⟨hx, ht, hS, hnS, hce, -⟩ := hz
    have hpot : ∀ i e,
        (0 < N.ceFlow x (i, e) → N.edgeCost e t (N.load x e) = π i (N.head e) - π i (N.tail e)) ∧
        (N.ceFlow x (i, e) = 0 → π i (N.head e) - π i (N.tail e) ≤ N.edgeCost e t (N.load x e)) := by
      intro i e
      refine ⟨fun hpos => ?_, fun _ => ?_⟩
      · by_cases hie : (i, e) ∈ S
        · exact (hS _ hie).symm
        · have := hce _ hie; linarith
      · by_cases hie : (i, e) ∈ S
        · exact (hS _ hie).le
        · exact hnS _ hie
    exact ⟨(CarbonPricingTraffic.lemma_5_1 N hN t ht x hx).2 fun i => ⟨π i, hpot i⟩, hpot⟩
  · -- statement 3: an equilibrium with shortest-path potentials lies in `P(S(λ), ℓ(λ))`
    intro t ht x hxw
    have hx : x ∈ (N.toInst hN).feasible := hxw.1
    have hwe : ∀ (i : Fin N.nI) (p q : N.SPath i), 0 < x ⟨i, p⟩ →
        (p.1.map fun e => N.edgeCost e t (N.load x e)).sum ≤
          (q.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
      intro i p q hp
      have := hxw.2 i p q hp
      rwa [pricedCost_eq hN t x, pricedCost_eq hN t x] at this
    have hwt := wt_nonneg hN ht hx
    set M : ℝ := ∑ e, N.edgeCost e t (N.load x e) with hM
    have hleM : ∀ i v (q : N.SPathBetween (N.src i) v), N.dist x t i v ≤ M := by
      intro i v q
      refine (dist_le i v q).trans ?_
      rw [← List.sum_toFinset _ q.2.1]
      exact Finset.sum_le_univ_sum_of_nonneg hwt
    let π : Fin N.nI → Fin N.nV → ℝ := fun i v =>
      if Nonempty (N.SPathBetween (N.src i) v) then N.dist x t i v else M
    refine ⟨π, fun i v hv => by simp only [π, if_pos hv], hx, ht, fun ie hie => ?_,
      fun ie hie => ?_, fun ie hie => ?_, fun e => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
    · simp only [PANetwork.activeSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hie
      obtain ⟨hr, heq⟩ := hie
      have hr2 := (dist_relax hN ht hx ie.1 ie.2 hr).1
      simp only [π, if_pos hr, if_pos hr2]; exact heq.symm
    · by_cases hr : Nonempty (N.SPathBetween (N.src ie.1) (N.tail ie.2))
      · obtain ⟨hr2, hle⟩ := dist_relax hN ht hx ie.1 ie.2 hr
        simp only [π, if_pos hr, if_pos hr2]; linarith
      · have hhead : π ie.1 (N.head ie.2) ≤ M := by
          simp only [π]; split_ifs with h
          · obtain ⟨q⟩ := h; exact hleM _ _ q
          · exact le_refl _
        simp only [π, if_neg hr]; linarith [hwt ie.2]
    · rcases (ceFlow_nonneg hN hx ie.1 ie.2).lt_or_eq with hpos | h0
      · exfalso; apply hie
        obtain ⟨p, he, hp⟩ := used_of_ceFlow_pos hpos
        obtain ⟨hr, heq⟩ := dist_used hN ht hx hwe ie.1 p ie.2 hp he
        simp only [PANetwork.activeSupport, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr, heq.symm⟩
      · exact h0.symm
    · exact (piece_bounds hN e (N.load x e)).1 k hk
    · exact ((piece_bounds hN e (N.load x e)).2 k hk).le
