-- Prove2me | solution 1 for CollectiveTreeExploration.Async.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:04:09.627536+00:00
-- url     : https://prove2.me/submissions/0977bed6-8e71-4022-8b00-0f232c9d47e8

import Mathlib
import Definitions.hex_40.hex_15.Def_CollectiveTreeExploration_Async_PowerRegularizer
import Definitions.hex_c5.hex_07.Def_CollectiveTreeExploration_Async_WeightedTree

namespace CollectiveTreeExploration.Async.MINLib
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
variable {T : WTree}
theorem root_mem (hT : T.IsGameTree) : T.root ∈ T.V := by
  obtain ⟨B, hB1, -, -⟩ := hT.positiveTree
  rw [← hB1]; exact B.root.2
theorem par_mem (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.par u ∈ T.V := by
  obtain ⟨B, -, hB2, -⟩ := hT.positiveTree
  rw [← hB2 ⟨u, hu⟩]; exact (B.parent ⟨u, hu⟩).2
theorem par_root (hT : T.IsGameTree) : T.par T.root = T.root := by
  obtain ⟨B, hB1, hB2, -⟩ := hT.positiveTree
  have h := hB2 B.root
  rw [B.parent_root, hB1] at h
  exact h.symm
theorem len_pos (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) : 0 < T.len u := by
  obtain ⟨B, hB1, -, hB3⟩ := hT.positiveTree
  rw [← hB3 ⟨u, hu⟩ hur]
  apply B.W_pos
  intro h; apply hur; rw [← hB1, ← h]
theorem exists_dep (hT : T.IsGameTree) : ∃ dep : ℕ → ℕ, dep T.root = 0 ∧
    ∀ u ∈ T.V, u ≠ T.root → dep (T.par u) + 1 = dep u := by
  obtain ⟨B, hB1, hB2, -⟩ := hT.positiveTree
  refine ⟨fun u => if h : u ∈ T.V then B.depth ⟨u, h⟩ else 0, ?_, ?_⟩
  · simp only [root_mem hT, dite_true]
    have : (⟨T.root, root_mem hT⟩ : {v // v ∈ T.V}) = B.root := Subtype.ext hB1.symm
    rw [this, B.depth_root]
  · intro u hu hur
    simp only [hu, par_mem hT hu, dite_true]
    have : (⟨T.par u, par_mem hT hu⟩ : {v // v ∈ T.V}) = B.parent ⟨u, hu⟩ :=
      Subtype.ext (hB2 ⟨u, hu⟩).symm
    rw [this]
    apply B.depth_parent
    intro h; apply hur; rw [← hB1, ← h]
noncomputable def depthFn (T : WTree) : ℕ → ℕ :=
  if h : ∃ dep : ℕ → ℕ, dep T.root = 0 ∧ ∀ u ∈ T.V, u ≠ T.root → dep (T.par u) + 1 = dep u
  then Classical.choose h else fun _ => 0
theorem depthFn_root (hT : T.IsGameTree) : depthFn T T.root = 0 := by
  have h := exists_dep hT
  unfold depthFn; rw [dif_pos h]; exact (Classical.choose_spec h).1
theorem depthFn_par (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (hur : u ≠ T.root) :
    depthFn T (T.par u) + 1 = depthFn T u := by
  have h := exists_dep hT
  unfold depthFn; rw [dif_pos h]; exact (Classical.choose_spec h).2 u hu hur
theorem depthFn_eq_zero (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    depthFn T u = 0 ↔ u = T.root := by
  constructor
  · intro h; by_contra hne; have := depthFn_par hT hu hne; omega
  · rintro rfl; exact depthFn_root hT
theorem iterate_mem_dep (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) (n : ℕ) :
    T.par^[n] u ∈ T.V ∧ depthFn T (T.par^[n] u) = depthFn T u - n := by
  induction n with
  | zero => simp [hu]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    refine ⟨par_mem hT h1, ?_⟩
    by_cases hr : T.par^[n] u = T.root
    · rw [hr, par_root hT, depthFn_root hT]
      rw [hr, depthFn_root hT] at h2; omega
    · have := depthFn_par hT h1 hr; omega
theorem iterate_dep_eq_root (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    T.par^[depthFn T u] u = T.root := by
  obtain ⟨h1, h2⟩ := iterate_mem_dep hT hu (depthFn T u)
  rw [Nat.sub_self] at h2
  exact (depthFn_eq_zero hT h1).1 h2
theorem desc_root (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) : T.Desc u T.root :=
  ⟨_, iterate_dep_eq_root hT hu⟩
theorem desc_refl (u : ℕ) : T.Desc u u := ⟨0, rfl⟩
theorem desc_par (u : ℕ) : T.Desc u (T.par u) := ⟨1, rfl⟩
theorem desc_trans {a b c : ℕ} (h1 : T.Desc a b) (h2 : T.Desc b c) : T.Desc a c := by
  obtain ⟨m, rfl⟩ := h1; obtain ⟨n, rfl⟩ := h2
  exact ⟨n + m, by rw [Function.iterate_add_apply]⟩
theorem desc_mem (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) : v ∈ T.V := by
  obtain ⟨n, rfl⟩ := h; exact (iterate_mem_dep hT hu n).1
theorem desc_dep_lt (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) (hne : u ≠ v) :
    depthFn T v < depthFn T u := by
  obtain ⟨n, rfl⟩ := h
  have h2 := (iterate_mem_dep hT hu n).2
  have hn : n ≠ 0 := by rintro rfl; exact hne rfl
  have hur : u ≠ T.root := by
    rintro rfl
    apply hne
    have : ∀ m, T.par^[m] T.root = T.root := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, par_root hT]
    rw [this]
  have := (depthFn_eq_zero hT hu).not.2 hur
  omega
theorem desc_dep_le (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) :
    depthFn T v ≤ depthFn T u := by
  by_cases hne : u = v
  · rw [hne]
  · exact (desc_dep_lt hT hu h hne).le
theorem desc_antisymm (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h1 : T.Desc u v)
    (h2 : T.Desc v u) : u = v := by
  by_contra hne
  have := desc_dep_lt hT hu h1 hne
  have := desc_dep_le hT (desc_mem hT hu h1) h2
  omega
theorem desc_chain {u a b : ℕ} (ha : T.Desc u a) (hb : T.Desc u b) : T.Desc a b ∨ T.Desc b a := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  rcases le_total i j with h | h
  · left; refine ⟨j - i, ?_⟩; rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
  · right; refine ⟨i - j, ?_⟩; rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
theorem mem_children {u c : ℕ} : c ∈ T.children u ↔ c ∈ T.V ∧ c ≠ u ∧ T.par c = u := by
  unfold WTree.children; simp [Finset.mem_filter]
theorem child_ne_root (hT : T.IsGameTree) {u c : ℕ} (hc : c ∈ T.children u) : c ≠ T.root := by
  rw [mem_children] at hc
  rintro rfl; exact hc.2.1 (by rw [← hc.2.2, par_root hT])
theorem child_dep (hT : T.IsGameTree) {u c : ℕ} (hc : c ∈ T.children u) :
    depthFn T c = depthFn T u + 1 := by
  have h := depthFn_par hT (mem_children.1 hc).1 (child_ne_root hT hc)
  rw [(mem_children.1 hc).2.2] at h; omega
theorem child_mem_V {u c : ℕ} (hc : c ∈ T.children u) : c ∈ T.V := (mem_children.1 hc).1
theorem desc_of_child {u c : ℕ} (hc : c ∈ T.children u) : T.Desc c u := by
  rw [← (mem_children.1 hc).2.2]; exact desc_par c
theorem not_desc_of_child (hT : T.IsGameTree) {u c : ℕ} (hc : c ∈ T.children u) :
    ¬ T.Desc u c := by
  intro h
  have hu : u ∈ T.V := by rw [← (mem_children.1 hc).2.2]; exact par_mem hT (child_mem_V hc)
  have := desc_dep_le hT hu h
  have := child_dep hT hc
  omega
theorem desc_eq_or_child (hT : T.IsGameTree) {u v : ℕ} (hu : u ∈ T.V) (h : T.Desc u v) :
    u = v ∨ ∃ c ∈ T.children v, T.Desc u c := by
  have hex : ∃ n, T.par^[n] u = v := h
  by_cases h0 : u = v
  · exact Or.inl h0
  right
  set n := Nat.find hex with hn
  have hspec : T.par^[n] u = v := Nat.find_spec hex
  have hn0 : n ≠ 0 := by intro h'; rw [h'] at hspec; exact h0 hspec
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨T.par^[m] u, ?_, ⟨m, rfl⟩⟩
  rw [mem_children]
  refine ⟨(iterate_mem_dep hT hu m).1, ?_, ?_⟩
  · intro h'; exact Nat.find_min hex (show m < n by omega) h'
  · rw [← Function.iterate_succ_apply' T.par m u, Nat.succ_eq_add_one, ← hm, hspec]
theorem children_desc_unique (hT : T.IsGameTree) {u w c c' : ℕ} (hw : w ∈ T.V)
    (hc : c ∈ T.children u) (hc' : c' ∈ T.children u) (h : T.Desc w c) (h' : T.Desc w c') :
    c = c' := by
  rcases desc_chain h h' with h1 | h1
  · by_contra hne
    have := desc_dep_lt hT (child_mem_V hc) h1 hne
    rw [child_dep hT hc, child_dep hT hc'] at this; omega
  · by_contra hne
    have := desc_dep_lt hT (child_mem_V hc') h1 (Ne.symm hne)
    rw [child_dep hT hc, child_dep hT hc'] at this; omega
theorem mem_leaves {ℓ : ℕ} : ℓ ∈ T.leaves ↔ ℓ ∈ T.V ∧ T.children ℓ = ∅ := by
  unfold WTree.leaves; simp [Finset.mem_filter]
theorem leaves_subset : T.leaves ⊆ T.V := fun _ h => (mem_leaves.1 h).1
theorem desc_leaf (hT : T.IsGameTree) {ℓ w : ℕ} (hℓ : ℓ ∈ T.leaves) (hw : w ∈ T.V)
    (h : T.Desc w ℓ) : w = ℓ := by
  rcases desc_eq_or_child hT hw h with h1 | ⟨c, hc, -⟩
  · exact h1
  · rw [(mem_leaves.1 hℓ).2] at hc; simp at hc
theorem exists_leaf_below (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V) :
    ∃ ℓ ∈ T.leaves, T.Desc ℓ u := by
  have hne : (T.V.filter (fun v => T.Desc v u)).Nonempty := ⟨u, by simp [hu, desc_refl]⟩
  obtain ⟨ℓ, hℓ, hmax⟩ := Finset.exists_max_image _ (depthFn T) hne
  simp only [Finset.mem_filter] at hℓ hmax
  refine ⟨ℓ, mem_leaves.2 ⟨hℓ.1, ?_⟩, hℓ.2⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have := hmax c ⟨child_mem_V hc, desc_trans (desc_of_child hc) hℓ.2⟩
  rw [child_dep hT hc] at this; omega
theorem mem_leavesBelow {u ℓ : ℕ} : ℓ ∈ T.leavesBelow u ↔ ℓ ∈ T.leaves ∧ T.Desc ℓ u := by
  unfold WTree.leavesBelow; simp [Finset.mem_filter]
theorem leaf_desc_root (hT : T.IsGameTree) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) : T.Desc ℓ T.root :=
  desc_root hT (leaves_subset hℓ)
theorem tree_induction (hT : T.IsGameTree) {P : ℕ → Prop}
    (h : ∀ u ∈ T.V, (∀ c ∈ T.children u, P c) → P u) : ∀ u ∈ T.V, P u := by
  suffices H : ∀ n, ∀ u ∈ T.V, (T.V.filter (fun v => T.Desc v u)).card = n → P u by
    intro u hu; exact H _ u hu rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hn
    apply h u hu
    intro c hc
    apply ih _ _ c (child_mem_V hc) rfl
    rw [← hn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, by simp [hu, desc_refl], ?_⟩
      simp only [Finset.mem_filter, not_and]
      intro _; exact not_desc_of_child hT hc
    · intro v; simp only [Finset.mem_filter]
      exact fun hv => ⟨hv.1, desc_trans hv.2 (desc_of_child hc)⟩
theorem mass_eq (hT : T.IsGameTree) (y : ℕ → ℝ) {u : ℕ} (hu : u ∈ T.V) :
    T.mass y u = y u + ∑ c ∈ T.children u, T.mass y c := by
  unfold WTree.mass
  have hset : T.V.filter (fun v => T.Desc v u) =
      insert u ((T.children u).biUnion (fun c => T.V.filter (fun v => T.Desc v c))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ⟨hw, h⟩
      rcases desc_eq_or_child hT hw h with h1 | ⟨c, hc, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨c, hc, hw, h2⟩
    · rintro (rfl | ⟨c, hc, hw, h2⟩)
      · exact ⟨hu, desc_refl _⟩
      · exact ⟨hw, desc_trans h2 (desc_of_child hc)⟩
  rw [hset, Finset.sum_insert, Finset.sum_biUnion]
  · intro c hc c' hc' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_filter] at hw hw'
    exact hne (children_desc_unique hT hw.1 hc hc' hw.2 hw'.2)
  · simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and]
    intro c hc _ h
    exact not_desc_of_child hT hc h
theorem mass_eq_sum_leaves (y : ℕ → ℝ) (hy : ∀ v, v ∉ T.leaves → y v = 0) (u : ℕ) :
    T.mass y u = ∑ ℓ ∈ T.leavesBelow u, y ℓ := by
  unfold WTree.mass WTree.leavesBelow
  symm
  apply Finset.sum_subset
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨leaves_subset hv.1, hv.2⟩
  · intro v hv hv'
    simp only [Finset.mem_filter] at hv hv'
    apply hy; intro h; exact hv' ⟨h, hv.2⟩
theorem mass_leaf (hT : T.IsGameTree) (y : ℕ → ℝ) {ℓ : ℕ} (hℓ : ℓ ∈ T.leaves) :
    T.mass y ℓ = y ℓ := by
  unfold WTree.mass
  have : T.V.filter (fun v => T.Desc v ℓ) = {ℓ} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, h⟩; exact desc_leaf hT hℓ hw h
    · rintro rfl; exact ⟨leaves_subset hℓ, desc_refl _⟩
  rw [this, Finset.sum_singleton]
theorem mass_root_eq (hT : T.IsGameTree) (y : ℕ → ℝ) : T.mass y T.root = ∑ v ∈ T.V, y v := by
  unfold WTree.mass
  congr 1
  ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hw => desc_root hT hw
theorem mass_root_frac (hT : T.IsGameTree) {k : ℕ} {y : ℕ → ℝ} (hy : T.IsFracConfig k y) :
    T.mass y T.root = k := by
  rw [mass_eq_sum_leaves y hy.1, ← hy.2.2]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ℓ; rw [mem_leavesBelow]
  exact ⟨fun h => h.1, fun h => ⟨h, leaf_desc_root hT h⟩⟩
theorem mass_nonneg {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) (u : ℕ) : 0 ≤ T.mass y u :=
  Finset.sum_nonneg (fun v _ => hy v)
theorem mass_le_root (hT : T.IsGameTree) {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) (u : ℕ) :
    T.mass y u ≤ T.mass y T.root := by
  unfold WTree.mass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v; simp only [Finset.mem_filter]
    exact fun h => ⟨h.1, desc_root hT h.1⟩
  · intro v _ _; exact hy v
theorem le_mass {y : ℕ → ℝ} (hy : ∀ v, 0 ≤ y v) {v u : ℕ} (hv : v ∈ T.V) (h : T.Desc v u) :
    y v ≤ T.mass y u := by
  unfold WTree.mass
  exact Finset.single_le_sum (f := y) (fun w _ => hy w) (by simp [hv, h])
theorem mem_pathVerts {a b w : ℕ} :
    w ∈ T.pathVerts a b ↔ w ∈ T.V ∧ T.Desc a w ∧ T.Desc w b ∧ w ≠ b := by
  unfold WTree.pathVerts; simp [Finset.mem_filter]
theorem mem_pathVerts_root (hT : T.IsGameTree) {a w : ℕ} :
    w ∈ T.pathVerts a T.root ↔ w ∈ T.V ∧ T.Desc a w ∧ w ≠ T.root := by
  rw [mem_pathVerts]
  constructor
  · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩; exact ⟨h1, h2, desc_root hT h1, h4⟩
theorem pathVerts_split (hT : T.IsGameTree) {a b c : ℕ} (ha : a ∈ T.V) (hab : T.Desc a b)
    (hbc : T.Desc b c) :
    T.pathVerts a c = T.pathVerts a b ∪ T.pathVerts b c ∧
      Disjoint (T.pathVerts a b) (T.pathVerts b c) := by
  have hb : b ∈ T.V := desc_mem hT ha hab
  constructor
  · ext w
    simp only [Finset.mem_union, mem_pathVerts]
    constructor
    · rintro ⟨hw, h1, h2, h3⟩
      rcases desc_chain h1 hab with h4 | h4
      · by_cases hwb : w = b
        · subst hwb; exact Or.inr ⟨hw, desc_refl _, h2, h3⟩
        · exact Or.inl ⟨hw, h1, h4, hwb⟩
      · exact Or.inr ⟨hw, h4, h2, h3⟩
    · rintro (⟨hw, h1, h2, h3⟩ | ⟨hw, h1, h2, h3⟩)
      · refine ⟨hw, h1, desc_trans h2 hbc, ?_⟩
        rintro rfl
        exact h3 (desc_antisymm hT hw h2 hbc)
      · exact ⟨hw, desc_trans hab h1, h2, h3⟩
  · rw [Finset.disjoint_left]
    intro w h1 h2
    rw [mem_pathVerts] at h1 h2
    exact h1.2.2.2 (desc_antisymm hT h1.1 h1.2.2.1 h2.2.1)
theorem pathVerts_insert (hT : T.IsGameTree) {a b : ℕ} (ha : a ∈ T.V) (hab : T.Desc a b)
    (hne : a ≠ b) : T.pathVerts a b = insert a (T.pathVerts (T.par a) b) := by
  ext w
  simp only [Finset.mem_insert, mem_pathVerts]
  constructor
  · rintro ⟨hw, ⟨n, hn⟩, h2, h3⟩
    by_cases hwa : w = a
    · exact Or.inl hwa
    · right
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exact absurd hn.symm hwa
        · omega⟩
      exact ⟨hw, ⟨m, by rw [← hn, Function.iterate_succ_apply]⟩, h2, h3⟩
  · rintro (rfl | ⟨hw, h1, h2, h3⟩)
    · exact ⟨ha, desc_refl _, hab, hne⟩
    · exact ⟨hw, desc_trans (desc_par a) h1, h2, h3⟩
theorem pathVerts_self (hT : T.IsGameTree) (a : ℕ) : T.pathVerts a a = ∅ := by
  ext w; simp only [mem_pathVerts, Finset.notMem_empty, iff_false, not_and]
  intro hw h1 h2 h; exact h (desc_antisymm hT hw h2 h1)
end CollectiveTreeExploration.Async.MINLib


namespace CollectiveTreeExploration.Async.MINLib
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
variable {T : WTree}
theorem eps_pos {k : ℕ} (hk : 2 ≤ k) : 0 < eps k := by
  unfold eps
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : (1 : ℝ) < 2 * k := by linarith
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos this)
theorem eps_le_one {k : ℕ} (hk : 2 ≤ k) : eps k ≤ 1 := by
  unfold eps
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < Real.log (2 * (k : ℝ)) := Real.log_pos (by linarith)
  rw [div_le_one h1]
  exact Real.log_le_log (by norm_num) (by linarith)
theorem pexp_eq (k : ℕ) : pexp k = 1 + eps k := rfl
theorem two_k_rpow_eps {k : ℕ} (hk : 2 ≤ k) : (2 * (k : ℝ)) ^ eps k = 4 / 3 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 < 2 * (k : ℝ) := by linarith
  have h1 : Real.log (2 * (k : ℝ)) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.rpow_def_of_pos h2]
  unfold eps
  rw [mul_div_cancel₀ _ h1, Real.exp_log (by norm_num)]
theorem conv_ineq {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1 + ε) + (1 + ε) * a ^ ε * (b - a) ≤ b ^ (1 + ε) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow hε.ne']; simp
    exact Real.rpow_nonneg hb _
  · have hs : (-1 : ℝ) ≤ b / a - 1 := by
      have : 0 ≤ b / a := div_nonneg hb ha.le
      linarith
    have h := one_add_mul_self_le_rpow_one_add hs (p := 1 + ε) (by linarith)
    rw [add_sub_cancel, Real.div_rpow hb ha.le] at h
    have hap : 0 < a ^ (1 + ε) := Real.rpow_pos_of_pos ha _
    have key : a ^ (1 + ε) = a * a ^ ε := by
      rw [Real.rpow_add ha, Real.rpow_one]
    rw [le_div_iff₀ hap] at h
    have e2 : (1 + ε) * a ^ ε * (b - a) = (1 + ε) * (b / a - 1) * a ^ (1 + ε) := by
      rw [key]; field_simp
    rw [e2]; nlinarith
theorem mass_lin (y z : ℕ → ℝ) (t : ℝ) (u : ℕ) :
    T.mass (fun v => y v + t * z v) u = T.mass y u + t * T.mass z u := by
  unfold WTree.mass; rw [Finset.sum_add_distrib, Finset.mul_sum]
theorem mass_sub (y z : ℕ → ℝ) (u : ℕ) :
    T.mass (fun v => y v - z v) u = T.mass y u - T.mass z u := by
  unfold WTree.mass; rw [Finset.sum_sub_distrib]
theorem pathVerts_root_eq (hT : T.IsGameTree) (ℓ : ℕ) :
    T.pathVerts ℓ T.root = (T.V.erase T.root).filter (fun u => T.Desc ℓ u) := by
  ext u; rw [mem_pathVerts_root hT]; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
theorem swap_sum (hT : T.IsGameTree) (y : ℕ → ℝ) (hy : ∀ v, v ∉ T.leaves → y v = 0)
    (g : ℕ → ℝ) :
    ∑ u ∈ T.V.erase T.root, g u * T.mass y u =
      ∑ ℓ ∈ T.leaves, y ℓ * ∑ u ∈ T.pathVerts ℓ T.root, g u := by
  simp_rw [mass_eq_sum_leaves y hy, pathVerts_root_eq hT]
  unfold WTree.leavesBelow
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun u _ => ?_))
  split_ifs <;> ring
theorem frac_leaves_nonempty (hT : T.IsGameTree) : T.leaves.Nonempty := by
  obtain ⟨ℓ, hℓ, -⟩ := exists_leaf_below hT (root_mem hT)
  exact ⟨ℓ, hℓ⟩
theorem eq_root_of_root_leaf (hT : T.IsGameTree) (hr : T.root ∈ T.leaves) {u : ℕ}
    (hu : u ∈ T.V) : u = T.root :=
  desc_leaf hT hr hu (desc_root hT hu)
theorem exists_minimizer (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) :
    ∃ y, T.IsFracMinimizer k y := by
  let ι := {x // x ∈ T.leaves}
  let e : (ι → ℝ) → ℕ → ℝ := fun w v => if h : v ∈ T.leaves then w ⟨v, h⟩ else 0
  let K : Set (ι → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = k}
  have he : ∀ v, Continuous (fun w : ι → ℝ => e w v) := by
    intro v
    by_cases h : v ∈ T.leaves
    · simp only [e, h, dite_true]; exact continuous_apply _
    · simp only [e, h, dite_false]; exact continuous_const
  have hF : Continuous (fun w => T.Phi k (e w)) := by
    unfold WTree.Phi WTree.mass
    apply continuous_finsetSum; intro u _
    apply Continuous.mul continuous_const
    apply Continuous.rpow_const
    · exact continuous_finsetSum _ (fun v _ => he v)
    · intro _; right; rw [pexp_eq]; linarith [eps_pos hk]
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hK : K = {w | 0 ≤ w} ∩ {w | ∑ i, w i = (k : ℝ)} := by
        ext w; simp only [K, Set.mem_inter_iff, Set.mem_setOf_eq, Pi.le_def, Pi.zero_apply]
      rw [hK]
      exact IsClosed.inter (isClosed_le continuous_const continuous_id)
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨k, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i), ← hw.2]
      exact Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hne : K.Nonempty := by
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by
      have : 0 < Fintype.card ι := by
        rw [Fintype.card_pos_iff]
        obtain ⟨ℓ, hℓ⟩ := frac_leaves_nonempty hT
        exact ⟨⟨ℓ, hℓ⟩⟩
      exact_mod_cast this.ne'
    refine ⟨fun _ => (k : ℝ) / Fintype.card ι, fun _ => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  obtain ⟨w0, hw0, hmin⟩ := hKc.exists_isMinOn hne hF.continuousOn
  have hfrac : ∀ w ∈ K, T.IsFracConfig k (e w) := by
    intro w hw
    refine ⟨fun v hv => by simp [e, hv], fun v => ?_, ?_⟩
    · by_cases h : v ∈ T.leaves
      · simp only [e, h, dite_true]; exact hw.1 _
      · simp [e, h]
    · rw [← hw.2, ← Finset.sum_attach T.leaves]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [e, i.2]
  refine ⟨e w0, hfrac w0 hw0, fun y' hy' => ?_⟩
  let w' : ι → ℝ := fun i => y' i
  have hw' : w' ∈ K := by
    refine ⟨fun i => hy'.2.1 _, ?_⟩
    rw [← hy'.2.2]; exact Finset.sum_coe_sort T.leaves y'
  have hew : e w' = y' := by
    funext v
    by_cases h : v ∈ T.leaves
    · simp [e, w', h]
    · simp [e, h, hy'.1 v h]
  have := hmin hw'
  simp only [Set.mem_setOf_eq] at this
  rw [hew] at this; exact this
theorem minimizer_unique (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {y z : ℕ → ℝ}
    (hy : T.IsFracMinimizer k y) (hz : T.IsFracMinimizer k z) : y = z := by
  have hp : 1 < pexp k := by rw [pexp_eq]; linarith [eps_pos hk]
  set w : ℕ → ℝ := fun v => (1 / 2 : ℝ) * y v + (1 / 2 : ℝ) * z v with hwdef
  have hw : T.IsFracConfig k w := by
    refine ⟨fun v hv => by simp [w, hy.1.1 v hv, hz.1.1 v hv], fun v => ?_, ?_⟩
    · have := hy.1.2.1 v; have := hz.1.2.1 v; simp only [w]; positivity
    · simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hy.1.2.2, hz.1.2.2]; ring
  have hmw : ∀ u, T.mass w u = (1 / 2 : ℝ) * T.mass y u + (1 / 2 : ℝ) * T.mass z u := by
    intro u; unfold WTree.mass; simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hyz : T.Phi k y = T.Phi k z := le_antisymm (hy.2 z hz.1) (hz.2 y hy.1)
  have hmasses : ∀ u ∈ T.V.erase T.root, T.mass y u = T.mass z u := by
    intro u hu
    by_contra hne
    have hsc := strictConvexOn_rpow hp
    have hlt : T.Phi k w < (1 / 2 : ℝ) * T.Phi k y + (1 / 2 : ℝ) * T.Phi k z := by
      unfold WTree.Phi
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_lt_sum
      · intro v hv
        have hlen : 0 ≤ T.len v :=
          (len_pos hT (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)).le
        rw [hmw]
        have := hsc.convexOn.2 (Set.mem_Ici.2 (mass_nonneg (T := T) hy.1.2.1 v))
          (Set.mem_Ici.2 (mass_nonneg (T := T) hz.1.2.1 v)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at this
        nlinarith
      · refine ⟨u, hu, ?_⟩
        have hlen : 0 < T.len u :=
          len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
        rw [hmw]
        have := hsc.2 (Set.mem_Ici.2 (mass_nonneg (T := T) hy.1.2.1 u))
          (Set.mem_Ici.2 (mass_nonneg (T := T) hz.1.2.1 u)) hne (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at this
        nlinarith
    have := hy.2 w hw
    linarith
  funext v
  by_cases hv : v ∈ T.leaves
  · by_cases hvr : v = T.root
    · 
      have hall : T.leaves = {T.root} := by
        ext ℓ; simp only [Finset.mem_singleton]
        constructor
        · intro hℓ; exact eq_root_of_root_leaf hT (hvr ▸ hv) (leaves_subset hℓ)
        · rintro rfl; exact hvr ▸ hv
      have h1 := hy.1.2.2; have h2 := hz.1.2.2
      rw [hall, Finset.sum_singleton] at h1 h2
      rw [hvr, h1, h2]
    · have := hmasses v (Finset.mem_erase.2 ⟨hvr, leaves_subset hv⟩)
      rwa [mass_leaf hT y hv, mass_leaf hT z hv] at this
  · rw [hy.1.1 v hv, hz.1.1 v hv]
end CollectiveTreeExploration.Async.MINLib


namespace CollectiveTreeExploration.Async.MINLib
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
variable {T : WTree}
noncomputable def pathSum (T : WTree) (k : ℕ) (y : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  ∑ u ∈ T.pathVerts ℓ T.root, T.len u * (T.mass y u) ^ eps k
noncomputable def edif (a b : ℕ) : ℕ → ℝ := fun v => (if v = a then 1 else 0) - (if v = b then 1 else 0)
theorem edif_frac {k : ℕ} {y : ℕ → ℝ} (hy : T.IsFracConfig k y) {a b : ℕ} (ha : a ∈ T.leaves)
    (hb : b ∈ T.leaves) {t : ℝ} (h1 : -y a ≤ t) (h2 : t ≤ y b) (hab : a ≠ b) :
    T.IsFracConfig k (fun v => y v + t * edif a b v) := by
  refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
  · have h1 : v ≠ a := fun h => hv (h ▸ ha)
    have h2 : v ≠ b := fun h => hv (h ▸ hb)
    simp [edif, h1, h2, hy.1 v hv]
  · unfold edif
    by_cases hva : v = a
    · subst hva; simp [hab]; linarith
    · by_cases hvb : v = b
      · subst hvb; simp [hva]; linarith
      · simp [hva, hvb]; exact hy.2.1 v
  · rw [Finset.sum_add_distrib, hy.2.2, ← Finset.mul_sum]
    unfold edif
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [ha, hb]
theorem edif_zero_off {a b : ℕ} (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) :
    ∀ v, v ∉ T.leaves → edif a b v = 0 := by
  intro v hv
  have h1 : v ≠ a := fun h => hv (h ▸ ha)
  have h2 : v ≠ b := fun h => hv (h ▸ hb)
  simp [edif, h1, h2]
theorem sum_edif (f : ℕ → ℝ) {a b : ℕ} (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) :
    ∑ ℓ ∈ T.leaves, edif a b ℓ * f ℓ = f a - f b := by
  unfold edif
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    if_pos ha, if_pos hb]
theorem mass_edif (hT : T.IsGameTree) {a b : ℕ} (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) (u : ℕ) :
    T.mass (edif a b) u = (if T.Desc a u then 1 else 0) - (if T.Desc b u then 1 else 0) := by
  unfold WTree.mass edif
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, leaves_subset ha, leaves_subset hb, true_and]
theorem minimizer_pos (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {y : ℕ → ℝ}
    (hy : T.IsFracMinimizer k y) : ∀ ℓ ∈ T.leaves, 0 < y ℓ := by
  intro ℓ hℓ
  by_contra hneg
  have hy0 : y ℓ = 0 := le_antisymm (not_lt.1 hneg) (hy.1.2.1 ℓ)
  have hε := eps_pos hk
  have hℓV := leaves_subset hℓ
  set A := T.V.filter (fun u => T.Desc ℓ u ∧ 0 < T.mass y u) with hA
  have hAne : A.Nonempty := ⟨T.root, by
    simp only [hA, Finset.mem_filter]
    refine ⟨root_mem hT, desc_root hT hℓV, ?_⟩
    rw [mass_root_frac hT hy.1]; exact_mod_cast (by omega : 0 < k)⟩
  obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A (depthFn T) hAne
  simp only [hA, Finset.mem_filter] at hvA
  obtain ⟨hvV, hℓv, hvpos⟩ := hvA
  obtain ⟨ℓ', hℓ'B, hℓ'pos⟩ : ∃ ℓ' ∈ T.leavesBelow v, 0 < y ℓ' := by
    by_contra hcon
    push Not at hcon
    rw [mass_eq_sum_leaves y hy.1.1] at hvpos
    have := Finset.sum_nonpos hcon
    linarith
  rw [mem_leavesBelow] at hℓ'B
  obtain ⟨hℓ'L, hℓ'v⟩ := hℓ'B
  have hℓ'V := leaves_subset hℓ'L
  have hne : ℓ ≠ ℓ' := by rintro rfl; linarith
  have hℓ'r : ℓ' ≠ T.root := by
    intro h
    apply hne
    rw [h] at hℓ'L
    rw [eq_root_of_root_leaf hT hℓ'L hℓV, h]
  have hzero : ∀ u ∈ T.V, T.Desc ℓ u → ¬ T.Desc ℓ' u → T.mass y u = 0 := by
    intro u hu h1 h2
    rcases desc_chain h1 hℓv with h3 | h3
    · have huv : u ≠ v := by rintro rfl; exact h2 hℓ'v
      by_contra hm
      have hm' : 0 < T.mass y u := lt_of_le_of_ne (mass_nonneg hy.1.2.1 u) (Ne.symm hm)
      have := hvmax u (by simp only [hA, Finset.mem_filter]; exact ⟨hu, h1, hm'⟩)
      have := desc_dep_lt hT hu h3 huv
      omega
    · exact absurd (desc_trans hℓ'v h3) h2
  set S := ∑ u ∈ T.V.erase T.root, T.len u with hS
  have hlen0 : 0 < T.len ℓ' := len_pos hT hℓ'V hℓ'r
  have hSpos : T.len ℓ' ≤ S :=
    Finset.single_le_sum (f := T.len)
      (fun u hu => (len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).le)
      (Finset.mem_erase.2 ⟨hℓ'r, hℓ'V⟩)
  set Acoef := T.len ℓ' * pexp k * (y ℓ' / 2) ^ eps k with hAc
  have hAcpos : 0 < Acoef := by
    have : 0 < pexp k := by rw [pexp_eq]; linarith
    have : 0 < (y ℓ' / 2) ^ eps k := Real.rpow_pos_of_pos (by linarith) _
    positivity
  set t := min (y ℓ' / 2) ((Acoef / (2 * S)) ^ (eps k)⁻¹) with ht
  have hSp : 0 < S := lt_of_lt_of_le hlen0 hSpos
  have htpos : 0 < t := lt_min (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
  have ht1 : t ≤ y ℓ' / 2 := min_le_left _ _
  have htε : t ^ eps k ≤ Acoef / (2 * S) := by
    calc t ^ eps k ≤ ((Acoef / (2 * S)) ^ (eps k)⁻¹) ^ eps k :=
          Real.rpow_le_rpow htpos.le (min_le_right _ _) hε.le
      _ = Acoef / (2 * S) := Real.rpow_inv_rpow (by positivity) hε.ne'
  have hfrac := edif_frac hy.1 hℓ hℓ'L (t := t) (by linarith [hy.1.2.1 ℓ]) (by linarith) hne
  have hmin := hy.2 _ hfrac
  have hbound : T.Phi k (fun v => y v + t * edif ℓ ℓ' v) ≤ T.Phi k y + (S * t ^ pexp k - Acoef * t) := by
    unfold WTree.Phi
    have hterm : ∀ u ∈ T.V.erase T.root,
        T.len u * T.mass (fun v => y v + t * edif ℓ ℓ' v) u ^ pexp k ≤
          T.len u * T.mass y u ^ pexp k +
            ((if u = ℓ' then 0 else T.len u * t ^ pexp k) - (if u = ℓ' then Acoef * t else 0)) := by
      intro u hu
      have huV := Finset.mem_of_mem_erase hu
      have hlen : 0 ≤ T.len u := (len_pos hT huV (Finset.ne_of_mem_erase hu)).le
      rw [mass_lin, mass_edif hT hℓ hℓ'L]
      have hmu := mass_nonneg (T := T) hy.1.2.1 u
      by_cases h1 : T.Desc ℓ u <;> by_cases h2 : T.Desc ℓ' u
      · have hu' : u ≠ ℓ' := by
          rintro rfl; exact hne (desc_leaf hT hℓ'L hℓV h1)
        simp only [h1, h2, if_true, sub_self, mul_zero, add_zero, hu', if_false]
        have : 0 ≤ T.len u * t ^ pexp k := mul_nonneg hlen (Real.rpow_nonneg htpos.le _)
        linarith
      · have hu' : u ≠ ℓ' := by rintro rfl; exact h2 (desc_refl _)
        simp only [h1, h2, if_true, if_false, sub_zero, mul_one, hu', hzero u huV h1 h2, zero_add]
        rw [Real.zero_rpow (by rw [pexp_eq]; linarith)]
        linarith
      · simp only [h1, h2, if_true, if_false, zero_sub, mul_neg, mul_one]
        have hyu : y ℓ' ≤ T.mass y u := le_mass hy.1.2.1 hℓ'V h2
        have hc := conv_ineq hε (a := T.mass y u - t) (b := T.mass y u) (by linarith) hmu
        rw [← pexp_eq] at hc
        by_cases hu' : u = ℓ'
        · subst hu'
          simp only [if_true]
          have hb : (y u / 2) ^ eps k ≤ (T.mass y u - t) ^ eps k :=
            Real.rpow_le_rpow (by linarith) (by linarith) hε.le
          have hp : 0 < pexp k := by rw [pexp_eq]; linarith
          have : Acoef * t ≤ T.len u * (pexp k * (T.mass y u - t) ^ eps k * t) := by
            rw [hAc]
            have := mul_le_mul_of_nonneg_left hb (mul_nonneg hlen hp.le)
            nlinarith
          rw [show T.mass y u + -t = T.mass y u - t by ring]
          nlinarith [mul_le_mul_of_nonneg_left (show (T.mass y u - t) ^ pexp k +
            pexp k * (T.mass y u - t) ^ eps k * (T.mass y u - (T.mass y u - t)) ≤
              T.mass y u ^ pexp k from hc) hlen]
        · simp only [hu', if_false, sub_zero]
          have hp : 0 < pexp k := by rw [pexp_eq]; linarith
          have hq : 0 ≤ pexp k * (T.mass y u - t) ^ eps k * t :=
            mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg (by linarith) _)) htpos.le
          rw [show T.mass y u + -t = T.mass y u - t by ring]
          have : (T.mass y u - t) ^ pexp k ≤ T.mass y u ^ pexp k := by
            have := hc; nlinarith
          have := mul_le_mul_of_nonneg_left this hlen
          have : 0 ≤ T.len u * t ^ pexp k := mul_nonneg hlen (Real.rpow_nonneg htpos.le _)
          linarith
      · have hu' : u ≠ ℓ' := by rintro rfl; exact h2 (desc_refl _)
        simp only [h1, h2, if_false, sub_self, mul_zero, add_zero, hu']
        have : 0 ≤ T.len u * t ^ pexp k := mul_nonneg hlen (Real.rpow_nonneg htpos.le _)
        linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_erase.2 ⟨hℓ'r, hℓ'V⟩)]
    have : ∑ u ∈ T.V.erase T.root, (if u = ℓ' then 0 else T.len u * t ^ pexp k) ≤ S * t ^ pexp k := by
      rw [hS, Finset.sum_mul]
      apply Finset.sum_le_sum; intro u hu
      split_ifs
      · exact mul_nonneg (len_pos hT (Finset.mem_of_mem_erase hu)
          (Finset.ne_of_mem_erase hu)).le (Real.rpow_nonneg htpos.le _)
      · exact le_rfl
    linarith
  have htp : t ^ pexp k = t * t ^ eps k := by
    rw [pexp_eq, Real.rpow_add htpos, Real.rpow_one]
  have : S * t ^ pexp k - Acoef * t < 0 := by
    rw [htp]
    have h1 : S * (t * t ^ eps k) ≤ S * (t * (Acoef / (2 * S))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htε htpos.le) hSp.le
    have h2 : S * (t * (Acoef / (2 * S))) = Acoef * t / 2 := by field_simp
    nlinarith
  linarith
theorem minimizer_FO (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {y : ℕ → ℝ}
    (hy : T.IsFracMinimizer k y) {a b : ℕ} (ha : a ∈ T.leaves) (hb : b ∈ T.leaves) :
    pathSum T k y a = pathSum T k y b := by
  by_cases hab : a = b
  · rw [hab]
  have hpos := minimizer_pos k hk hT hy
  have hε := eps_pos hk
  have hp1 : 1 ≤ pexp k := by rw [pexp_eq]; linarith
  set φ : ℝ → ℝ := fun t => T.Phi k (fun v => y v + t * edif a b v) with hφ
  have hloc : IsLocalMin φ 0 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨min (y a) (y b), lt_min (hpos a ha) (hpos b hb), fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt] at ht
    have hfr := edif_frac hy.1 ha hb (t := t) (by linarith [min_le_left (y a) (y b)])
      (by linarith [min_le_right (y a) (y b)]) hab
    have := hy.2 _ hfr
    simp only [hφ, zero_mul, add_zero]
    exact this
  have hder : HasDerivAt φ (∑ u ∈ T.V.erase T.root,
      (T.len u * pexp k * T.mass y u ^ eps k) * T.mass (edif a b) u) 0 := by
    have : φ = fun t => ∑ u ∈ T.V.erase T.root,
        T.len u * (T.mass y u + t * T.mass (edif a b) u) ^ pexp k := by
      funext t; simp only [hφ]; unfold WTree.Phi; simp_rw [mass_lin]
    rw [this]
    apply HasDerivAt.fun_sum
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => T.mass y u + t * T.mass (edif a b) u)
        (T.mass (edif a b) u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (T.mass (edif a b) u)).const_add (T.mass y u)
    have h2 := (h1.rpow_const (p := pexp k) (Or.inr hp1)).const_mul (T.len u)
    refine h2.congr_deriv ?_
    rw [zero_mul, add_zero, show pexp k - 1 = eps k by rw [pexp_eq]; ring]
    ring
  have h0 := hloc.hasDerivAt_eq_zero hder
  rw [swap_sum hT _ (edif_zero_off ha hb), sum_edif _ ha hb] at h0
  have hp : 0 < pexp k := by linarith
  unfold pathSum
  have e1 : ∀ c, ∑ u ∈ T.pathVerts c T.root, T.len u * pexp k * T.mass y u ^ eps k =
      pexp k * ∑ u ∈ T.pathVerts c T.root, T.len u * T.mass y u ^ eps k := by
    intro c; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e1, e1] at h0
  have : pexp k * (∑ u ∈ T.pathVerts a T.root, T.len u * T.mass y u ^ eps k -
      ∑ u ∈ T.pathVerts b T.root, T.len u * T.mass y u ^ eps k) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith
theorem phi_eq_of_pathSum (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {y : ℕ → ℝ}
    (hy : T.IsFracConfig k y) {c : ℝ} (hc : ∀ ℓ ∈ T.leaves, pathSum T k y ℓ = c) :
    T.Phi k y = c * k := by
  have hε := eps_pos hk
  unfold WTree.Phi
  have : ∀ u ∈ T.V.erase T.root, T.len u * T.mass y u ^ pexp k =
      (T.len u * T.mass y u ^ eps k) * T.mass y u := by
    intro u _
    rw [pexp_eq, Real.rpow_add' (mass_nonneg hy.2.1 u) (by linarith), Real.rpow_one]; ring
  rw [Finset.sum_congr rfl this, swap_sum hT y hy.1]
  rw [← hy.2.2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
  rw [← hc ℓ hℓ]; unfold pathSum; ring
theorem minimizer_of_FO (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {y : ℕ → ℝ}
    (hy : T.IsFracConfig k y) {c : ℝ} (hc : ∀ ℓ ∈ T.leaves, pathSum T k y ℓ = c) :
    T.IsFracMinimizer k y := by
  have hε := eps_pos hk
  refine ⟨hy, fun y' hy' => ?_⟩
  have hd : ∀ v, v ∉ T.leaves → (fun v => y' v - y v) v = 0 := by
    intro v hv; simp [hy.1 v hv, hy'.1 v hv]
  have key : ∑ u ∈ T.V.erase T.root, (T.len u * pexp k * T.mass y u ^ eps k) *
      T.mass (fun v => y' v - y v) u = 0 := by
    rw [swap_sum hT _ hd]
    have : ∀ ℓ ∈ T.leaves, (y' ℓ - y ℓ) *
        ∑ u ∈ T.pathVerts ℓ T.root, T.len u * pexp k * T.mass y u ^ eps k =
        (y' ℓ - y ℓ) * (pexp k * c) := by
      intro ℓ hℓ
      rw [← hc ℓ hℓ]; unfold pathSum; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, Finset.sum_sub_distrib, hy.2.2, hy'.2.2]
    ring
  unfold WTree.Phi
  have hle : ∀ u ∈ T.V.erase T.root, T.len u * T.mass y u ^ pexp k +
      (T.len u * pexp k * T.mass y u ^ eps k) * T.mass (fun v => y' v - y v) u ≤
        T.len u * T.mass y' u ^ pexp k := by
    intro u hu
    have hlen : 0 ≤ T.len u :=
      (len_pos hT (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)).le
    have h := conv_ineq hε (mass_nonneg (T := T) hy.2.1 u) (mass_nonneg (T := T) hy'.2.1 u)
    rw [← pexp_eq] at h
    rw [mass_sub]
    nlinarith [mul_le_mul_of_nonneg_left h hlen]
  have := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib, key, add_zero] at this
  exact this
theorem fracMin_isMin (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) :
    T.IsFracMinimizer k (T.fracMin k) := by
  have h := exists_minimizer k hk hT
  unfold WTree.fracMin; rw [dif_pos h]; exact Classical.choose_spec h
theorem fracMin_static_main (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) :
    T.IsFracMinimizer k (T.fracMin k) ∧
    (∀ y : ℕ → ℝ, T.IsFracMinimizer k y → y = T.fracMin k) ∧
    (∀ ℓ ∈ T.leaves, 0 < T.fracMin k ℓ) ∧
    (∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root, T.len u * (T.mass (T.fracMin k) u) ^ eps k =
      T.Phi k (T.fracMin k) / k) ∧
    (∀ y : ℕ → ℝ, T.IsFracConfig k y → (∀ ℓ ∈ T.leaves, 0 < y ℓ) →
      (∃ c : ℝ, ∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root, T.len u * (T.mass y u) ^ eps k = c) →
      y = T.fracMin k) := by
  have hmin := fracMin_isMin k hk hT
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨hmin, fun y hy => minimizer_unique k hk hT hy hmin, minimizer_pos k hk hT hmin,
    ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨ℓ0, hℓ0⟩ := frac_leaves_nonempty hT
    have hc : ∀ ℓ' ∈ T.leaves, pathSum T k (T.fracMin k) ℓ' = pathSum T k (T.fracMin k) ℓ0 :=
      fun ℓ' hℓ' => minimizer_FO k hk hT hmin hℓ' hℓ0
    have hΦ := phi_eq_of_pathSum k hk hT hmin.1 hc
    rw [hΦ, mul_div_cancel_right₀ _ hkpos.ne']
    exact hc ℓ hℓ
  · rintro y hy - ⟨c, hc⟩
    exact minimizer_unique k hk hT (minimizer_of_FO k hk hT hy hc) hmin
end CollectiveTreeExploration.Async.MINLib


namespace CollectiveTreeExploration.Async.MINLib
open scoped BigOperators
open Classical
open CollectiveTreeExploration.Async
variable {T : WTree}
theorem fracMin_FO (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) :
    ∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root, T.rho k u = T.Phi k (T.fracMin k) / k :=
  (fracMin_static_main k hk T hT).2.2.2.1
theorem fracMin_nonneg (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) : ∀ v, 0 ≤ T.fracMin k v :=
  (fracMin_isMin k hk hT).1.2.1
theorem mass_bounds (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {x : ℕ → ℕ}
    (hI : T.InvI x (T.fracMin k)) {u : ℕ} (hu : u ∈ T.V) :
    1 / 2 ≤ T.mass (T.fracMin k) u ∧ T.mass (T.fracMin k) u ≤ k := by
  have hnn := fracMin_nonneg k hk hT
  obtain ⟨ℓ, hℓ, hd⟩ := exists_leaf_below hT hu
  refine ⟨(hI ℓ hℓ).1.trans (le_mass hnn (leaves_subset hℓ) hd), ?_⟩
  rw [← mass_root_frac hT (fracMin_isMin k hk hT).1]
  exact mass_le_root hT hnn u
theorem half_rpow_eps (k : ℕ) (hk : 2 ≤ k) : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ eps k := by
  have h := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (eps_le_one hk)
  rwa [Real.rpow_one] at h
theorem k_rpow_eps (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) ^ eps k = (1 / 2 : ℝ) ^ eps k * (4 / 3) := by
  rw [← two_k_rpow_eps hk, ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 1; ring
theorem k_rpow_eps_le (k : ℕ) (hk : 2 ≤ k) : (k : ℝ) ^ eps k ≤ 4 / 3 := by
  rw [← two_k_rpow_eps hk]
  exact Real.rpow_le_rpow (by positivity) (by linarith) (eps_pos hk).le
theorem rho_bounds (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {x : ℕ → ℕ}
    (hI : T.InvI x (T.fracMin k)) {u : ℕ} (hu : u ∈ T.V) (hr : u ≠ T.root) :
    T.len u * (1 / 2 : ℝ) ^ eps k ≤ T.rho k u ∧ T.rho k u ≤ T.len u * (k : ℝ) ^ eps k := by
  have hε := eps_pos hk
  have hlen := (len_pos hT hu hr).le
  obtain ⟨h1, h2⟩ := mass_bounds k hk hT hI hu
  unfold WTree.rho
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) h1 hε.le) hlen,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) h2 hε.le) hlen⟩
theorem height_indep (k : ℕ) (hk : 2 ≤ k) (hT : T.IsGameTree) {u : ℕ} (hu : u ∈ T.V)
    {ℓ ℓ' : ℕ} (hℓ : ℓ ∈ T.leavesBelow u) (hℓ' : ℓ' ∈ T.leavesBelow u) :
    T.approxHeightVia k u ℓ = T.approxHeightVia k u ℓ' := by
  rw [mem_leavesBelow] at hℓ hℓ'
  have hFO := fracMin_FO k hk hT
  have hur := desc_root hT hu
  have split : ∀ a, a ∈ T.leaves → T.Desc a u →
      ∑ w ∈ T.pathVerts a T.root, T.rho k w =
        T.approxHeightVia k u a + ∑ w ∈ T.pathVerts u T.root, T.rho k w := by
    intro a ha hau
    obtain ⟨he, hd⟩ := pathVerts_split hT (leaves_subset ha) hau hur
    rw [he, Finset.sum_union hd]; rfl
  have e1 := split ℓ hℓ.1 hℓ.2
  have e2 := split ℓ' hℓ'.1 hℓ'.2
  rw [hFO ℓ hℓ.1] at e1
  rw [hFO ℓ' hℓ'.1] at e2
  linarith
theorem lemma_3_4_main (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) :
    (∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root, T.len u * (T.mass (T.fracMin k) u) ^ eps k =
      T.Phi k (T.fracMin k) / k) ∧
    (∀ x : ℕ → ℕ, T.IsIntConfig k x → T.InvI x (T.fracMin k) →
      ∀ u ∈ T.V, u ≠ T.root → T.len u / 2 ≤ T.rho k u ∧ T.rho k u ≤ 2 * T.len u) ∧
    (∀ u ∈ T.V, ∀ ℓ ∈ T.leavesBelow u, ∀ ℓ' ∈ T.leavesBelow u,
      T.approxHeightVia k u ℓ = T.approxHeightVia k u ℓ') ∧
    T.hgt k T.root = T.Phi k (T.fracMin k) / k := by
  refine ⟨(fracMin_static_main k hk T hT).2.2.2.1, ?_, fun u hu ℓ hℓ ℓ' hℓ' =>
    height_indep k hk hT hu hℓ hℓ', ?_⟩
  · intro x _ hI u hu hr
    obtain ⟨h1, h2⟩ := rho_bounds k hk hT hI hu hr
    have hlen := (len_pos hT hu hr).le
    have a1 := half_rpow_eps k hk
    have a2 := k_rpow_eps_le k hk
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left a1 hlen]
    · nlinarith [mul_le_mul_of_nonneg_left a2 hlen]
  · have hne : (T.leavesBelow T.root).Nonempty := by
      obtain ⟨ℓ, hℓ, _⟩ := exists_leaf_below hT (root_mem hT)
      exact ⟨ℓ, mem_leavesBelow.2 ⟨hℓ, leaf_desc_root hT hℓ⟩⟩
    unfold WTree.hgt
    rw [dif_pos hne]
    have hm := (mem_leavesBelow.1 (Finset.min'_mem _ hne)).1
    exact fracMin_FO k hk hT _ hm
theorem lemma_3_5_main (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) :
    ∀ v ∈ T.V, ∀ ℓ ∈ T.leavesBelow v, ∀ ℓ' ∈ T.leavesBelow v, ℓ ≠ ℓ' →
      T.dist ℓ' v / T.dist ℓ v ≤ 4 / 3 := by
  intro v hv ℓ hℓ ℓ' hℓ' _
  have hε := eps_pos hk
  have hnr : ∀ a, ∀ w ∈ T.pathVerts a v, w ∈ T.V ∧ w ≠ T.root := by
    intro a w hw
    rw [mem_pathVerts] at hw
    obtain ⟨hwV, _, hwv, hne⟩ := hw
    refine ⟨hwV, fun h => hne ?_⟩
    subst h
    exact desc_antisymm hT (root_mem hT) hwv (desc_root hT hv)
  have lo : (1 / 2 : ℝ) ^ eps k * T.dist ℓ' v ≤ T.approxHeightVia k v ℓ' := by
    unfold WTree.dist WTree.approxHeightVia
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w hw
    obtain ⟨h1, h2⟩ := hnr ℓ' w hw
    have := (rho_bounds k hk hT hI h1 h2).1
    linarith
  have hi : T.approxHeightVia k v ℓ ≤ (k : ℝ) ^ eps k * T.dist ℓ v := by
    unfold WTree.dist WTree.approxHeightVia
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro w hw
    obtain ⟨h1, h2⟩ := hnr ℓ w hw
    have := (rho_bounds k hk hT hI h1 h2).2
    linarith
  have heq := height_indep k hk hT hv hℓ hℓ'
  rw [k_rpow_eps k hk] at hi
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ eps k := Real.rpow_pos_of_pos (by norm_num) _
  have key : T.dist ℓ' v ≤ 4 / 3 * T.dist ℓ v := by
    have : (1 / 2 : ℝ) ^ eps k * T.dist ℓ' v ≤ (1 / 2 : ℝ) ^ eps k * (4 / 3 * T.dist ℓ v) := by
      rw [heq] at hi; nlinarith
    exact le_of_mul_le_mul_left this hpos
  have hd0 : 0 ≤ T.dist ℓ v := by
    unfold WTree.dist
    exact Finset.sum_nonneg (fun w hw => (len_pos hT (hnr ℓ w hw).1 (hnr ℓ w hw).2).le)
  rcases hd0.eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_iff₀ h]; linarith
end CollectiveTreeExploration.Async.MINLib


open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async
theorem solution (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) :
    (∀ ℓ ∈ T.leaves, ∑ u ∈ T.pathVerts ℓ T.root, T.len u * (T.mass (T.fracMin k) u) ^ eps k =
      T.Phi k (T.fracMin k) / k) ∧
    (∀ x : ℕ → ℕ, T.IsIntConfig k x → T.InvI x (T.fracMin k) →
      ∀ u ∈ T.V, u ≠ T.root → T.len u / 2 ≤ T.rho k u ∧ T.rho k u ≤ 2 * T.len u) ∧
    (∀ u ∈ T.V, ∀ ℓ ∈ T.leavesBelow u, ∀ ℓ' ∈ T.leavesBelow u,
      T.approxHeightVia k u ℓ = T.approxHeightVia k u ℓ') ∧
    T.hgt k T.root = T.Phi k (T.fracMin k) / k :=
  CollectiveTreeExploration.Async.MINLib.lemma_3_4_main k hk T hT
