-- Prove2me | solution 1 for CollectiveTreeExploration.Async.Optimality.fork_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:56.766509+00:00
-- url     : https://prove2.me/submissions/097a70c2-929a-44b7-971b-e48fea1c313f

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.TreeL
open CollectiveTreeExploration.Async.LB
lemma layer_nil : layer [] = {[]} := by simp [layer]
lemma layer_snoc (p : List Update) (u : Update) : layer (p ++ [u]) = applyUpdate (layer p) u := by
  simp [layer, List.foldl_append]
lemma mem_applyUpdate {L : Finset (List ℕ)} {u : Update} {v : List ℕ} :
    v ∈ applyUpdate L u ↔ (v ∈ L ∧ v ≠ u.1) ∨ ∃ i < u.2, v = u.1 ++ [i] := by
  simp only [applyUpdate, Finset.mem_union, Finset.mem_erase, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨i, hi, rfl⟩
lemma mem_ancestors {S : Finset (List ℕ)} {v : List ℕ} : v ∈ ancestors S ↔ ∃ s ∈ S, v <+: s := by
  simp [ancestors, List.mem_inits]
lemma self_mem_ancestors {S : Finset (List ℕ)} {v : List ℕ} (hv : v ∈ S) : v ∈ ancestors S :=
  mem_ancestors.2 ⟨v, hv, List.prefix_refl v⟩
lemma ancestors_mono {S S' : Finset (List ℕ)} (h : S ⊆ S') : ancestors S ⊆ ancestors S' := by
  intro v hv; obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv; exact mem_ancestors.2 ⟨s, h hs, hvs⟩
lemma mem_treeNodes {h : List Update} {v : List ℕ} :
    v ∈ treeNodes h ↔ ∃ p, p <+: h ∧ v ∈ ancestors (layer p) := by
  unfold treeNodes
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ⟨h.take t, List.take_prefix t h, hv⟩
  · rintro ⟨p, hp, hv⟩
    refine ⟨p.length, ?_, ?_⟩
    · simp only [Finset.mem_range]; have := hp.length_le; omega
    · rw [List.prefix_iff_eq_take.1 hp] at hv
      simpa [List.take_take] using hv
lemma treeNodes_snoc (p : List Update) (u : Update) :
    treeNodes (p ++ [u]) = treeNodes p ∪ ancestors (layer (p ++ [u])) := by
  ext v
  rw [Finset.mem_union, mem_treeNodes, mem_treeNodes]
  constructor
  · rintro ⟨q, hq, hv⟩
    rcases List.prefix_concat_iff.1 hq with rfl | hq'
    · exact Or.inr hv
    · exact Or.inl ⟨q, hq', hv⟩
  · rintro (⟨q, hq, hv⟩ | hv)
    · exact ⟨q, hq.trans (List.prefix_append _ _), hv⟩
    · exact ⟨p ++ [u], List.prefix_refl _, hv⟩
lemma treeNodes_mono {p h : List Update} (hp : p <+: h) : treeNodes p ⊆ treeNodes h := by
  intro v hv
  obtain ⟨q, hq, hv⟩ := mem_treeNodes.1 hv
  exact mem_treeNodes.2 ⟨q, hq.trans hp, hv⟩
lemma layer_sub_treeNodes (p : List Update) : layer p ⊆ treeNodes p := by
  intro v hv; exact mem_treeNodes.2 ⟨p, List.prefix_refl _, self_mem_ancestors hv⟩
lemma ancestors_sub_treeNodes (p : List Update) : ancestors (layer p) ⊆ treeNodes p := by
  intro v hv; exact mem_treeNodes.2 ⟨p, List.prefix_refl _, hv⟩
lemma treeNodes_nil : treeNodes [] = {[]} := by
  ext v; rw [mem_treeNodes]
  constructor
  · rintro ⟨q, hq, hv⟩
    rw [List.prefix_nil.1 hq, layer_nil] at hv
    obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv
    rw [Finset.mem_singleton] at hs ⊢; subst hs; exact List.prefix_nil.1 hvs
  · intro hv; rw [Finset.mem_singleton] at hv; subst hv
    exact ⟨[], List.prefix_refl _, by rw [layer_nil]; exact self_mem_ancestors (by simp)⟩
lemma prefix_closed {h : List Update} {v w : List ℕ} (hv : v ∈ treeNodes h) (hw : w <+: v) :
    w ∈ treeNodes h := by
  obtain ⟨q, hq, hv⟩ := mem_treeNodes.1 hv
  obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv
  exact mem_treeNodes.2 ⟨q, hq, mem_ancestors.2 ⟨s, hs, hw.trans hvs⟩⟩
lemma nil_mem_treeNodes (h : List Update) : [] ∈ treeNodes h :=
  treeNodes_mono (List.nil_prefix) (by rw [treeNodes_nil]; simp)
lemma wf_nil : WellFormed [] := by
  intro p u hpu; exact absurd (List.prefix_nil.1 hpu) (by simp)
lemma wf_snoc_iff {p : List Update} {u : Update} :
    WellFormed (p ++ [u]) ↔ WellFormed p ∧ u.1 ∈ layer p ∧ (layer (p ++ [u])).Nonempty := by
  constructor
  · intro hh
    refine ⟨fun q v hq => hh q v (hq.trans (List.prefix_append _ _)), hh p u (List.prefix_refl _)⟩
  · rintro ⟨hp, hu, hne⟩ q v hq
    rcases List.prefix_concat_iff.1 hq with heq | hq'
    · obtain ⟨h1, h2⟩ := List.append_inj' heq rfl
      subst h1; rw [List.singleton_inj] at h2; subst h2; exact ⟨hu, hne⟩
    · exact hp q v hq'
lemma wf_prefix {h p : List Update} (hh : WellFormed h) (hp : p <+: h) : WellFormed p :=
  fun q u hq => hh q u (hq.trans hp)
lemma width_prefix {w : ℕ} {h p : List Update} (hh : HasWidth w h) (hp : p <+: h) : HasWidth w p :=
  fun q hq => hh q (hq.trans hp)
lemma wf_induction {P : List Update → Prop} (h0 : P [])
    (hs : ∀ p u, WellFormed (p ++ [u]) → P p → P (p ++ [u])) :
    ∀ h, WellFormed h → P h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; exact h0
  | append_singleton p u ih =>
    intro hh; exact hs p u hh (ih (wf_snoc_iff.1 hh).1)
lemma treeNodes_snoc_sub {p : List Update} {u : Update} (hu : u.1 ∈ layer p) {v : List ℕ}
    (hv : v ∈ treeNodes (p ++ [u])) : v ∈ treeNodes p ∨ ∃ i < u.2, v = u.1 ++ [i] := by
  rw [treeNodes_snoc, Finset.mem_union] at hv
  rcases hv with hv | hv
  · exact Or.inl hv
  obtain ⟨s, hs, hvs⟩ := mem_ancestors.1 hv
  rw [layer_snoc, mem_applyUpdate] at hs
  rcases hs with ⟨hs, _⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl (ancestors_sub_treeNodes p (mem_ancestors.2 ⟨s, hs, hvs⟩))
  · rcases List.prefix_concat_iff.1 hvs with rfl | hvs'
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl (prefix_closed (layer_sub_treeNodes p hu) hvs')
lemma leaf_maximal : ∀ h, WellFormed h → ∀ ℓ ∈ layer h, ∀ v ∈ treeNodes h, ℓ <+: v → v = ℓ := by
  apply wf_induction
  · intro ℓ hℓ v hv hlv
    rw [layer_nil, Finset.mem_singleton] at hℓ
    rw [treeNodes_nil, Finset.mem_singleton] at hv
    rw [hv, hℓ]
  · intro p u hwf ih ℓ hℓ v hv hlv
    obtain ⟨_, hu, _⟩ := wf_snoc_iff.1 hwf
    rw [layer_snoc, mem_applyUpdate] at hℓ
    rcases treeNodes_snoc_sub hu hv with hv' | ⟨j, hj, rfl⟩
    · rcases hℓ with ⟨hℓ, _⟩ | ⟨i, hi, rfl⟩
      · exact ih ℓ hℓ v hv' hlv
      · have h1 := ih u.1 hu v hv' ((List.prefix_append _ _).trans hlv)
        have := hlv.length_le; rw [h1] at this; simp at this
    · rcases hℓ with ⟨hℓ, hne⟩ | ⟨i, hi, rfl⟩
      · rcases List.prefix_concat_iff.1 hlv with heq | hlv'
        · have h1 := ih u.1 hu ℓ (layer_sub_treeNodes p hℓ) (by rw [heq]; exact List.prefix_append _ _)
          rw [heq] at h1; simp at h1
        · exact absurd (ih ℓ hℓ u.1 (layer_sub_treeNodes p hu) hlv').symm hne
      · exact (hlv.eq_of_length (by simp)).symm
lemma fresh {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) (i : ℕ) :
    u.1 ++ [i] ∉ treeNodes p := by
  intro hmem
  obtain ⟨hp, hu, _⟩ := wf_snoc_iff.1 hwf
  have := leaf_maximal p hp u.1 hu _ hmem (List.prefix_append _ _)
  simp at this
lemma treeNodes_snoc_eq {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) :
    treeNodes (p ++ [u]) = treeNodes p ∪ (Finset.range u.2).image (fun i => u.1 ++ [i]) := by
  obtain ⟨_, hu, _⟩ := wf_snoc_iff.1 hwf
  ext v
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hv
    rcases treeNodes_snoc_sub hu hv with h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, Finset.mem_range.2 hi, rfl⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact treeNodes_mono (List.prefix_append _ _) h
    · apply layer_sub_treeNodes
      rw [layer_snoc, mem_applyUpdate]
      exact Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩
lemma numNodes_nil : numNodes [] = 1 := by simp [numNodes, treeNodes_nil]
lemma numNodes_snoc {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u])) :
    numNodes (p ++ [u]) = numNodes p + u.2 := by
  unfold numNodes
  rw [treeNodes_snoc_eq hwf, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun i j hij => by simpa using hij), Finset.card_range]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv'
    exact fresh hwf i hv
lemma cost_snoc (x : FracAlg) (p : List Update) (u : Update) :
    cost x (p ++ [u]) = cost x p +
      transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by
  unfold cost
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
  · rw [List.take_append_of_le_length (le_refl _), List.take_length,
      show p.length + 1 = (p ++ [u]).length by simp, List.take_length]
lemma cost_nil (x : FracAlg) : cost x [] = 0 := by simp [cost]
lemma transport_nonneg (S : Finset (List ℕ)) (μ ν : List ℕ → ℝ) : 0 ≤ transport S μ ν := by
  unfold transport; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
lemma cost_nonneg (x : FracAlg) (h : List Update) : 0 ≤ cost x h := by
  unfold cost; exact Finset.sum_nonneg (fun _ _ => transport_nonneg _ _ _)
end CollectiveTreeExploration.Async.LB.TreeL


open scoped BigOperators
namespace CollectiveTreeExploration.Async.LB.TreeL
open CollectiveTreeExploration.Async.LB
lemma nodeMass_nonneg {S : Finset (List ℕ)} {μ : List ℕ → ℝ} (hμ : ∀ v, 0 ≤ μ v) (u : List ℕ) :
    0 ≤ nodeMass S μ u := by
  unfold nodeMass; exact Finset.sum_nonneg (fun v _ => by split_ifs <;> simp [hμ v])
lemma fork_transport_ge {p : List Update} {u : Update} (hwf : WellFormed (p ++ [u]))
    {μ ν : List ℕ → ℝ} (hμ : IsConfig (layer p) μ) (hν : IsConfig (layer (p ++ [u])) ν) :
    μ u.1 ≤ transport (layer p ∪ layer (p ++ [u])) μ ν := by
  obtain ⟨hp, hu, _⟩ := wf_snoc_iff.1 hwf
  set ℓ := u.1
  set S := layer p ∪ layer (p ++ [u])
  set K := (Finset.range u.2).image (fun i => ℓ ++ [i]) with hK
  have hkidL : ∀ i < u.2, ℓ ++ [i] ∈ layer (p ++ [u]) := by
    intro i hi; rw [layer_snoc, mem_applyUpdate]; exact Or.inr ⟨i, hi, rfl⟩
  have hsub : insert ℓ K ⊆ ancestors S := by
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact self_mem_ancestors (Finset.mem_union_left _ hu)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact self_mem_ancestors (Finset.mem_union_right _ (hkidL i (Finset.mem_range.1 hi)))
  have hℓK : ℓ ∉ K := by
    intro h; obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
    have := congrArg List.length hi; simp at this
  have hμ0 : ∀ v, μ v ≠ 0 → v ∈ layer p := fun v hv => by
    by_contra h; exact hv (hμ.2.1 v h)
  have hν0 : ∀ v, ν v ≠ 0 → v ∈ layer (p ++ [u]) := fun v hv => by
    by_contra h; exact hv (hν.2.1 v h)
  have hMμℓ : μ ℓ ≤ nodeMass S μ ℓ := by
    unfold nodeMass
    calc μ ℓ = (if ℓ <+: ℓ then μ ℓ else 0) := by simp
      _ ≤ ∑ v ∈ S, (if ℓ <+: v then μ v else 0) :=
        Finset.single_le_sum (s := S) (f := fun v => if ℓ <+: v then μ v else 0)
          (fun v _ => by split_ifs <;> simp [hμ.1 v]) (Finset.mem_union_left _ hu)
  have hMμK : ∀ i, nodeMass S μ (ℓ ++ [i]) = 0 := by
    intro i
    unfold nodeMass
    apply Finset.sum_eq_zero
    intro v _
    split_ifs with hv
    · by_contra hne
      have hvL := hμ0 v hne
      have := leaf_maximal p hp ℓ hu v (layer_sub_treeNodes p hvL)
        ((List.prefix_append _ _).trans hv)
      rw [this] at hv; have := hv.length_le; simp at this
    · rfl
  have hMνℓ : nodeMass S ν ℓ ≤ ∑ i ∈ Finset.range u.2, nodeMass S ν (ℓ ++ [i]) := by
    unfold nodeMass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with hv
    · by_cases hne : ν v = 0
      · rw [hne]; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hν.1 v])
      · have hvL := hν0 v hne
        rw [layer_snoc, mem_applyUpdate] at hvL
        rcases hvL with ⟨hvL, hvne⟩ | ⟨j, hj, rfl⟩
        · exact absurd (leaf_maximal p hp ℓ hu v (layer_sub_treeNodes p hvL) hv) hvne
        · show ν (ℓ ++ [j]) ≤ ∑ i ∈ Finset.range u.2, if ℓ ++ [i] <+: ℓ ++ [j] then ν (ℓ ++ [j]) else 0
          calc ν (ℓ ++ [j]) = (if ℓ ++ [j] <+: ℓ ++ [j] then ν (ℓ ++ [j]) else 0) := by simp
            _ ≤ _ := Finset.single_le_sum (f := fun i => if ℓ ++ [i] <+: ℓ ++ [j] then ν (ℓ ++ [j]) else 0)
              (fun i _ => by split_ifs <;> simp [hν.1 _]) (Finset.mem_range.2 hj)
    · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hν.1 v])
  unfold transport
  calc μ ℓ ≤ (nodeMass S μ ℓ - nodeMass S ν ℓ) + ∑ i ∈ Finset.range u.2, nodeMass S ν (ℓ ++ [i]) := by
        linarith
    _ ≤ |nodeMass S μ ℓ - nodeMass S ν ℓ| + ∑ v ∈ K, |nodeMass S μ v - nodeMass S ν v| := by
        gcongr
        · exact le_abs_self _
        · rw [hK, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
          apply Finset.sum_le_sum; intro i _
          rw [hMμK i, zero_sub, abs_neg]; exact le_abs_self _
    _ = ∑ v ∈ insert ℓ K, |nodeMass S μ v - nodeMass S ν v| := by rw [Finset.sum_insert hℓK]
    _ ≤ ∑ v ∈ ancestors S, |nodeMass S μ v - nodeMass S ν v| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
theorem fork_count_aux (W : ℕ) (θ : ℝ) (x : FracAlg) (hx : FeasibleW W x) :
    ∀ h : List Update, WellFormed h → HasWidth W h →
    (∀ (p : List Update) (u : Update), p ++ [u] <+: h → 1 ≤ u.2 → θ < x p u.1) →
    θ * ((numNodes h : ℝ) - 1) ≤ (W : ℝ) * cost x h := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _ _ _; simp [numNodes_nil, cost_nil]
  | append_singleton p u ih =>
    intro hwf hW hfork
    have hpp : p <+: p ++ [u] := List.prefix_append _ _
    have ihp := ih (wf_snoc_iff.1 hwf).1 (width_prefix hW hpp)
      (fun q v hq hc => hfork q v (hq.trans hpp) hc)
    rw [numNodes_snoc hwf, cost_snoc]
    have hstep : θ * (u.2 : ℝ) ≤ (W : ℝ) *
        transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by
      have hT := transport_nonneg (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u]))
      rcases Nat.eq_zero_or_pos u.2 with h0 | hpos
      · rw [h0]; simp; positivity
      have hθ := hfork p u (List.prefix_refl _) hpos
      have hcfg1 := hx p (wf_snoc_iff.1 hwf).1 (width_prefix hW hpp)
      have hcfg2 := hx (p ++ [u]) hwf hW
      have hge := fork_transport_ge hwf hcfg1 hcfg2
      have hcW : u.2 ≤ W := by
        have : (Finset.range u.2).image (fun i => u.1 ++ [i]) ⊆ layer (p ++ [u]) := by
          intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
          rw [layer_snoc, mem_applyUpdate]; exact Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩
        have h1 := Finset.card_le_card this
        rw [Finset.card_image_of_injective _ (fun i j hij => by simpa using hij), Finset.card_range] at h1
        exact h1.trans (hW _ (List.prefix_refl _))
      have hcWR : (u.2 : ℝ) ≤ W := by exact_mod_cast hcW
      by_cases hθ0 : θ ≤ 0
      · have : θ * (u.2 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ0 (by positivity)
        have : 0 ≤ (W : ℝ) * transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) := by positivity
        linarith
      · push Not at hθ0
        calc θ * (u.2 : ℝ) ≤ θ * W := mul_le_mul_of_nonneg_left hcWR hθ0.le
          _ ≤ x p u.1 * W := mul_le_mul_of_nonneg_right hθ.le (by positivity)
          _ ≤ transport (layer p ∪ layer (p ++ [u])) (x p) (x (p ++ [u])) * W :=
              mul_le_mul_of_nonneg_right hge (by positivity)
          _ = _ := by ring
    push_cast
    nlinarith
end CollectiveTreeExploration.Async.LB.TreeL


open scoped BigOperators
open CollectiveTreeExploration.Async
theorem solution (W : ℕ) (θ : ℝ) (x : LB.FracAlg) (hx : LB.FeasibleW W x)
    (h : List LB.Update) (hh : LB.WellFormed h) (hW : LB.HasWidth W h)
    (hfork : ∀ (p : List LB.Update) (u : LB.Update), p ++ [u] <+: h → 1 ≤ u.2 → θ < x p u.1) :
    θ * ((LB.numNodes h : ℝ) - 1) ≤ (W : ℝ) * LB.cost x h :=
  LB.TreeL.fork_count_aux W θ x hx h hh hW hfork
