-- Prove2me | solution 1 for FTInterfacesQLDPC.lemma_41
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:49.95291+00:00
-- url     : https://prove2.me/submissions/4b4aa621-bb47-47f3-9081-6ea5475dc783

import Mathlib
import Definitions.hex_41.hex_a4.Def_FTInterfacesQLDPC_FailureTree

open FTInterfacesQLDPC

/-! ### Ancestry on the nodes of the tree -/

lemma l41_anc_refl {z : ℕ} (v : Node z) : Node.AncOrSelf v v := ⟨le_rfl, fun _ _ _ => rfl⟩

lemma l41_anc_trans {z : ℕ} {u v w : Node z} (h1 : Node.AncOrSelf u v)
    (h2 : Node.AncOrSelf v w) : Node.AncOrSelf u w := by
  refine ⟨h1.1.trans h2.1, fun k hk1 hk2 => ?_⟩
  have hk3 : k < (v.1 : ℕ) := lt_of_lt_of_le hk1 h1.1
  rw [h1.2 k hk1 hk3, h2.2 k hk3 hk2]

lemma l41_node_ext {z : ℕ} {u v : Node z} (h1 : (u.1 : ℕ) = v.1)
    (h2 : ∀ (k : ℕ) (hu : k < (u.1 : ℕ)) (hv : k < (v.1 : ℕ)), u.2 ⟨k, hu⟩ = v.2 ⟨k, hv⟩) :
    u = v := by
  obtain ⟨⟨a, ha⟩, f⟩ := u
  obtain ⟨⟨b, hb⟩, g⟩ := v
  simp only at h1
  subst h1
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext k
  exact h2 k.1 k.2 k.2

lemma l41_anc_eq_of_depth {z : ℕ} {u v : Node z} (h : Node.AncOrSelf u v)
    (hd : (u.1 : ℕ) = v.1) : u = v :=
  l41_node_ext hd (fun k hu hv => h.2 k hu hv)

lemma l41_anc_antisymm {z : ℕ} {u v : Node z} (h1 : Node.AncOrSelf u v)
    (h2 : Node.AncOrSelf v u) : u = v :=
  l41_anc_eq_of_depth h1 (le_antisymm h1.1 h2.1)

/-- The child of `w` in direction `b`. -/
def l41_child {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) : Node z :=
  ⟨⟨(w.1 : ℕ) + 1, hw⟩, Fin.snoc (α := fun _ => Bool) w.2 b⟩

lemma l41_child_fst {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) :
    ((l41_child w hw b).1 : ℕ) = (w.1 : ℕ) + 1 := rfl

lemma l41_child_bit_lt {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) (k : ℕ)
    (hk : k < (w.1 : ℕ)) (hk' : k < ((l41_child w hw b).1 : ℕ)) :
    (l41_child w hw b).2 ⟨k, hk'⟩ = w.2 ⟨k, hk⟩ := by
  simp [l41_child, Fin.snoc, hk]
  rfl

lemma l41_child_bit_eq {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool)
    (hk' : (w.1 : ℕ) < ((l41_child w hw b).1 : ℕ)) :
    (l41_child w hw b).2 ⟨w.1, hk'⟩ = b := by
  simp [l41_child, Fin.snoc]

lemma l41_anc_child {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) :
    Node.AncOrSelf w (l41_child w hw b) := by
  refine ⟨by simp [l41_child], fun k hk1 hk2 => ?_⟩
  rw [l41_child_bit_lt w hw b k hk1 hk2]

lemma l41_bit_of_child_anc {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool)
    (v : Node z) (h : Node.AncOrSelf (l41_child w hw b) v) (hv : (w.1 : ℕ) < (v.1 : ℕ)) :
    v.2 ⟨w.1, hv⟩ = b := by
  have hk' : (w.1 : ℕ) < ((l41_child w hw b).1 : ℕ) := by simp [l41_child]
  rw [← h.2 (w.1 : ℕ) hk' hv, l41_child_bit_eq w hw b hk']

lemma l41_depth_lt_of_child_anc {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool)
    (v : Node z) (h : Node.AncOrSelf (l41_child w hw b) v) : (w.1 : ℕ) < (v.1 : ℕ) := by
  have := h.1
  rw [l41_child_fst] at this
  omega

lemma l41_child_disjoint {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (v : Node z)
    (h0 : Node.AncOrSelf (l41_child w hw false) v)
    (h1 : Node.AncOrSelf (l41_child w hw true) v) : False := by
  have hv := l41_depth_lt_of_child_anc w hw false v h0
  have e0 := l41_bit_of_child_anc w hw false v h0 hv
  have e1 := l41_bit_of_child_anc w hw true v h1 hv
  rw [e0] at e1
  exact Bool.false_ne_true e1

lemma l41_step {z : ℕ} (w v : Node z) (h : Node.AncOrSelf w v) (hne : w ≠ v) :
    ∃ hw : (w.1 : ℕ) + 1 < z, ∃ b, Node.AncOrSelf (l41_child w hw b) v := by
  have hlt : (w.1 : ℕ) < (v.1 : ℕ) := by
    rcases lt_or_eq_of_le h.1 with h' | h'
    · exact h'
    · exact absurd (l41_anc_eq_of_depth h h') hne
  have hw : (w.1 : ℕ) + 1 < z := by have := v.1.2; omega
  refine ⟨hw, v.2 ⟨w.1, hlt⟩, ?_, ?_⟩
  · rw [l41_child_fst]; omega
  · intro k hk1 hk2
    have hk1' : k < (w.1 : ℕ) + 1 := by rw [l41_child_fst] at hk1; exact hk1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk1' with hk | hk
    · rw [l41_child_bit_lt w hw _ k hk hk1]
      exact h.2 k hk hk2
    · subst hk
      rw [l41_child_bit_eq]

lemma l41_leaf_anc {z : ℕ} {w v : Node z} (hw : (w.1 : ℕ) + 1 = z) (h : Node.AncOrSelf w v) :
    w = v := by
  apply l41_anc_eq_of_depth h
  have := v.1.2
  have := h.1
  omega

/-! ### Probabilities of events of the failure process -/

lemma l41_pw_nonneg {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (ω : Node z → Bool) : 0 ≤ patternWeight q ω := by
  unfold patternWeight
  apply Finset.prod_nonneg
  intro v _
  split_ifs <;> linarith [hq v]

lemma l41_pr_nonneg {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (A : (Node z → Bool) → Prop) : 0 ≤ treePr q A := by
  unfold treePr
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact l41_pw_nonneg q hq ω
  · exact le_rfl

lemma l41_pr_mono {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    {A B : (Node z → Bool) → Prop} (h : ∀ ω, A ω → B ω) : treePr q A ≤ treePr q B := by
  unfold treePr
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · rw [if_pos ha, if_pos (h ω ha)]
  · rw [if_neg ha]
    split_ifs
    · exact l41_pw_nonneg q hq ω
    · exact le_rfl

lemma l41_pr_congr {z : ℕ} (q : Node z → ℝ) {A B : (Node z → Bool) → Prop}
    (h : ∀ ω, A ω ↔ B ω) : treePr q A = treePr q B := by
  have : A = B := funext fun ω => propext (h ω)
  rw [this]

lemma l41_pr_or {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (A B : (Node z → Bool) → Prop) :
    treePr q (fun ω => A ω ∨ B ω) ≤ treePr q A + treePr q B := by
  unfold treePr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have := l41_pw_nonneg q hq ω
  by_cases ha : A ω
  · rw [if_pos (Or.inl ha), if_pos ha]
    split_ifs <;> linarith
  · by_cases hb : B ω
    · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb]
      linarith
    · rw [if_neg (by tauto), if_neg ha, if_neg hb]
      linarith

lemma l41_sum_pw {z : ℕ} (q : Node z → ℝ) : ∑ ω : Node z → Bool, patternWeight q ω = 1 := by
  classical
  unfold patternWeight
  rw [← Fintype.prod_sum (fun (v : Node z) (b : Bool) => if b then q v else 1 - q v)]
  simp

lemma l41_pr_true {z : ℕ} (q : Node z → ℝ) : treePr q (fun _ => True) = 1 := by
  unfold treePr
  simp only [if_true]
  exact l41_sum_pw q

lemma l41_pr_le_one {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (A : (Node z → Bool) → Prop) : treePr q A ≤ 1 :=
  (l41_pr_mono q hq (fun _ _ => trivial)).trans_eq (l41_pr_true q)

lemma l41_pr_node {z : ℕ} (q : Node z → ℝ) (w : Node z) :
    treePr q (fun ω => ω w = true) = q w := by
  classical
  unfold treePr patternWeight
  calc _ = ∑ ω : Node z → Bool, ∏ v, (if v = w then (if ω v = true then q v else 0)
          else (if ω v = true then q v else 1 - q v)) := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : ω w = true
        · rw [if_pos h]
          apply Finset.prod_congr rfl
          intro v _
          by_cases hv : v = w
          · subst hv; simp [h]
          · simp [hv]
        · rw [if_neg h]
          symm
          apply Finset.prod_eq_zero (Finset.mem_univ w)
          simp [h]
    _ = q w := by
        rw [← Fintype.prod_sum (fun (v : Node z) (b : Bool) =>
          if v = w then (if b = true then q v else 0) else (if b = true then q v else 1 - q v))]
        rw [Finset.prod_eq_single w]
        · simp
        · intro v _ hv
          simp [hv]
        · simp

lemma l41_pr_indep {z : ℕ} (q : Node z → ℝ) (S : Node z → Prop) [DecidablePred S]
    (A B : (Node z → Bool) → Prop)
    (hA : ∀ ω ω' : Node z → Bool, (∀ v, S v → ω v = ω' v) → (A ω ↔ A ω'))
    (hB : ∀ ω ω' : Node z → Bool, (∀ v, ¬ S v → ω v = ω' v) → (B ω ↔ B ω')) :
    treePr q (fun ω => A ω ∧ B ω) = treePr q A * treePr q B := by
  classical
  let mix : (Node z → Bool) → (Node z → Bool) → (Node z → Bool) :=
    fun ω ω' v => if S v then ω v else ω' v
  let σ : (Node z → Bool) × (Node z → Bool) → (Node z → Bool) × (Node z → Bool) :=
    fun p => (mix p.1 p.2, mix p.2 p.1)
  have hσ : Function.Involutive σ := by
    intro p
    refine Prod.ext ?_ ?_
    · funext v
      simp only [σ, mix]
      split_ifs <;> rfl
    · funext v
      simp only [σ, mix]
      split_ifs <;> rfl
  have hpw : ∀ ω ω' : Node z → Bool,
      patternWeight q (mix ω ω') * patternWeight q (mix ω' ω) =
        patternWeight q ω * patternWeight q ω' := by
    intro ω ω'
    unfold patternWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    simp only [mix]
    split_ifs <;> ring
  let F : (Node z → Bool) × (Node z → Bool) → ℝ := fun p =>
    (if A p.1 then patternWeight q p.1 else 0) * (if B p.2 then patternWeight q p.2 else 0)
  let G : (Node z → Bool) × (Node z → Bool) → ℝ := fun p =>
    (if A p.1 ∧ B p.1 then patternWeight q p.1 else 0) * patternWeight q p.2
  have hFG : ∀ p, F p = G (σ p) := by
    rintro ⟨ω, ω'⟩
    have hA' : A (mix ω ω') ↔ A ω := hA _ _ (fun v hv => by simp [mix, hv])
    have hB' : B (mix ω ω') ↔ B ω' := hB _ _ (fun v hv => by simp [mix, hv])
    show (if A ω then patternWeight q ω else 0) * (if B ω' then patternWeight q ω' else 0) =
      (if A (mix ω ω') ∧ B (mix ω ω') then patternWeight q (mix ω ω') else 0) *
        patternWeight q (mix ω' ω)
    by_cases ha : A ω
    · by_cases hb : B ω'
      · rw [if_pos ha, if_pos hb,
          if_pos (show A (mix ω ω') ∧ B (mix ω ω') from ⟨hA'.mpr ha, hB'.mpr hb⟩), hpw]
      · rw [if_neg hb,
          if_neg (show ¬ (A (mix ω ω') ∧ B (mix ω ω')) from fun h => hb (hB'.mp h.2))]
        simp
    · rw [if_neg ha,
        if_neg (show ¬ (A (mix ω ω') ∧ B (mix ω ω')) from fun h => ha (hA'.mp h.1))]
      simp
  have hL : treePr q (fun ω => A ω ∧ B ω) = ∑ p, G p := by
    unfold treePr
    rw [Fintype.sum_prod_type]
    simp only [G]
    rw [← Finset.sum_mul_sum, l41_sum_pw, mul_one]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : A ω ∧ B ω
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hR : treePr q A * treePr q B = ∑ p, F p := by
    unfold treePr
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hL, hR, Finset.sum_congr rfl (fun p _ => hFG p)]
  exact (Equiv.sum_comp (Function.Involutive.toPerm σ hσ) G).symm

/-! ### The events `E_w` -/

/-- `E_w`: every node of `T` in the subtree of `w` has a failed ancestor-or-self that lies in
the subtree of `w`. -/
def l41_E {z : ℕ} (T : Finset (Node z)) (w : Node z) (ω : Node z → Bool) : Prop :=
  ∀ v ∈ T, Node.AncOrSelf w v → ∃ u, Node.AncOrSelf w u ∧ Node.AncOrSelf u v ∧ ω u = true

lemma l41_E_local {z : ℕ} (T : Finset (Node z)) (w : Node z) (ω ω' : Node z → Bool)
    (h : ∀ u, Node.AncOrSelf w u → ω u = ω' u) : l41_E T w ω ↔ l41_E T w ω' := by
  constructor
  · intro hE v hv hwv
    obtain ⟨u, h1, h2, h3⟩ := hE v hv hwv
    exact ⟨u, h1, h2, by rw [← h u h1]; exact h3⟩
  · intro hE v hv hwv
    obtain ⟨u, h1, h2, h3⟩ := hE v hv hwv
    exact ⟨u, h1, h2, by rw [h u h1]; exact h3⟩

lemma l41_E_rec {z : ℕ} (T : Finset (Node z)) (w : Node z) (hw : (w.1 : ℕ) + 1 < z)
    (ω : Node z → Bool) (hE : l41_E T w ω) :
    ω w = true ∨ (l41_E T (l41_child w hw false) ω ∧ l41_E T (l41_child w hw true) ω) := by
  by_cases hω : ω w = true
  · exact Or.inl hω
  · right
    have key : ∀ b, l41_E T (l41_child w hw b) ω := by
      intro b v hv hcv
      have hwv : Node.AncOrSelf w v := l41_anc_trans (l41_anc_child w hw b) hcv
      obtain ⟨u, h1, h2, h3⟩ := hE v hv hwv
      have hne : w ≠ u := by
        rintro rfl
        exact hω h3
      obtain ⟨hw', b', hcu⟩ := l41_step w u h1 hne
      have hcv' : Node.AncOrSelf (l41_child w hw' b') v := l41_anc_trans hcu h2
      have hvd := l41_depth_lt_of_child_anc w hw b v hcv
      have e1 := l41_bit_of_child_anc w hw' b' v hcv' hvd
      have e2 := l41_bit_of_child_anc w hw b v hcv hvd
      have hb : b' = b := e1.symm.trans e2
      subst hb
      exact ⟨u, hcu, h2, h3⟩
    exact ⟨key false, key true⟩

lemma l41_pr_rec {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (T : Finset (Node z)) (w : Node z) (hw : (w.1 : ℕ) + 1 < z) :
    treePr q (l41_E T w) ≤ q w + treePr q (l41_E T (l41_child w hw false)) *
      treePr q (l41_E T (l41_child w hw true)) := by
  classical
  calc treePr q (l41_E T w)
      ≤ treePr q (fun ω => ω w = true ∨ (l41_E T (l41_child w hw false) ω ∧
          l41_E T (l41_child w hw true) ω)) := l41_pr_mono q hq (l41_E_rec T w hw)
    _ ≤ treePr q (fun ω => ω w = true) + treePr q (fun ω => l41_E T (l41_child w hw false) ω ∧
          l41_E T (l41_child w hw true) ω) := l41_pr_or q hq _ _
    _ = q w + treePr q (l41_E T (l41_child w hw false)) *
          treePr q (l41_E T (l41_child w hw true)) := by
        rw [l41_pr_node]
        congr 1
        apply l41_pr_indep q (fun u => Node.AncOrSelf (l41_child w hw false) u)
        · intro ω ω' hωω'
          exact l41_E_local T _ ω ω' hωω'
        · intro ω ω' hωω'
          apply l41_E_local T _ ω ω'
          intro u hu
          apply hωω' u
          intro h0
          exact l41_child_disjoint w hw u h0 hu

/-! ### Leaves, the sets `T_w`, node weights -/

/-- Leaves below `w`. -/
noncomputable def l41_leaves {z : ℕ} (w : Node z) : Finset (Node z) := by
  classical exact Finset.univ.filter (fun ℓ : Node z => ℓ.IsLeaf ∧ Node.AncOrSelf w ℓ)

lemma l41_mem_leaves {z : ℕ} (w ℓ : Node z) :
    ℓ ∈ l41_leaves w ↔ ℓ.IsLeaf ∧ Node.AncOrSelf w ℓ := by
  classical
  unfold l41_leaves
  simp

/-- `T_w`: the nodes of `T` in the subtree of `w`. -/
noncomputable def l41_Tw {z : ℕ} (T : Finset (Node z)) (w : Node z) : Finset (Node z) := by
  classical exact T.filter (fun v => Node.AncOrSelf w v)

lemma l41_mem_Tw {z : ℕ} (T : Finset (Node z)) (w v : Node z) :
    v ∈ l41_Tw T w ↔ v ∈ T ∧ Node.AncOrSelf w v := by
  classical
  unfold l41_Tw
  simp

lemma l41_nodeWeight_le {z : ℕ} (X : Finset (Node z)) (w : Node z)
    (hX : ∀ u ∈ X, Node.AncOrSelf w u) : nodeWeight X ≤ (l41_leaves w).card := by
  classical
  unfold nodeWeight
  apply Finset.card_le_card
  intro ℓ hℓ
  rw [Finset.mem_filter] at hℓ
  rw [l41_mem_leaves]
  obtain ⟨_, hleaf, u, hu, hul⟩ := hℓ
  exact ⟨hleaf, l41_anc_trans (hX u hu) hul⟩

lemma l41_nodeWeight_union {z : ℕ} (X Y : Finset (Node z))
    (hXY : ∀ ℓ : Node z, (∃ u ∈ X, Node.AncOrSelf u ℓ) → (∃ u ∈ Y, Node.AncOrSelf u ℓ) → False) :
    nodeWeight (X ∪ Y) = nodeWeight X + nodeWeight Y := by
  classical
  unfold nodeWeight
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ℓ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, u, hu, hul⟩
      rcases hu with h | h
      · exact Or.inl ⟨hl, u, h, hul⟩
      · exact Or.inr ⟨hl, u, h, hul⟩
    · rintro (⟨hl, u, hu, hul⟩ | ⟨hl, u, hu, hul⟩)
      · exact ⟨hl, u, Or.inl hu, hul⟩
      · exact ⟨hl, u, Or.inr hu, hul⟩
  · rw [Finset.disjoint_left]
    intro ℓ h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hXY ℓ h1.2.2 h2.2.2

/-! ### The main recursive bound -/

lemma l41_main {z : ℕ} (q : Node z → ℝ) (δbar : ℝ) (hq : TreeHyp q δbar)
    (T : Finset (Node z)) (hT : IsTreeAntichain T) :
    ∀ h : ℕ, ∀ w : Node z, z - 1 - (w.1 : ℕ) = h →
      (l41_leaves w).card ≤ 2 ^ h ∧
      (1 ≤ (l41_Tw T w).card →
        treePr q (l41_E T w) ≤
          (4 : ℝ) ^ (l41_Tw T w).card / 2 * δbar ^ (2 * nodeWeight (l41_Tw T w)) -
            δbar ^ (2 ^ (z - (w.1 : ℕ)))) := by
  obtain ⟨hδ0, hδ1, hqv⟩ := hq
  have hq01 : ∀ v, 0 ≤ q v ∧ q v ≤ 1 := fun v =>
    ⟨(hqv v).1, (hqv v).2.trans (pow_le_one₀ hδ0.le (by linarith))⟩
  -- `δ̄^{2^{z-y}} ≤ δ̄^{2W}` whenever `W ≤ 2^{z-1-y}`
  have hD_le : ∀ (w : Node z) (W h : ℕ), z - 1 - (w.1 : ℕ) = h → W ≤ 2 ^ h →
      δbar ^ (2 ^ (z - (w.1 : ℕ))) ≤ δbar ^ (2 * W) := by
    intro w W h hh hW
    apply pow_le_pow_of_le_one hδ0.le (by linarith)
    have : z - (w.1 : ℕ) = h + 1 := by have := w.1.2; omega
    rw [this, pow_succ]
    omega
  -- a node of `T`
  have hmemT : ∀ w ∈ T, l41_Tw T w = {w} := by
    intro w hw
    ext v
    rw [l41_mem_Tw, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hwv⟩
      by_contra hne
      exact hT v hv w hw hne hwv
    · intro hv
      rw [hv]
      exact ⟨hw, l41_anc_refl w⟩
  have hE_mem : ∀ w ∈ T, treePr q (l41_E T w) ≤ q w := by
    intro w hw
    rw [← l41_pr_node q w]
    apply l41_pr_mono q hq01
    intro ω hE
    obtain ⟨u, h1, h2, h3⟩ := hE w hw (l41_anc_refl w)
    rw [← l41_anc_antisymm h2 h1]
    exact h3
  have hmem_case : ∀ (w : Node z) (h : ℕ), z - 1 - (w.1 : ℕ) = h →
      (l41_leaves w).card ≤ 2 ^ h → w ∈ T →
      treePr q (l41_E T w) ≤
        (4 : ℝ) ^ (l41_Tw T w).card / 2 * δbar ^ (2 * nodeWeight (l41_Tw T w)) -
          δbar ^ (2 ^ (z - (w.1 : ℕ))) := by
    intro w h hh hL hwT
    rw [hmemT w hwT, Finset.card_singleton]
    have hW : nodeWeight ({w} : Finset (Node z)) ≤ 2 ^ h :=
      (l41_nodeWeight_le {w} w (by simp [l41_anc_refl])).trans hL
    have hD := hD_le w _ h hh hW
    have hPq := hE_mem w hwT
    have hqD := (hqv w).2
    norm_num
    linarith
  intro h
  induction h with
  | zero =>
    intro w hw
    have hleaf : (w.1 : ℕ) + 1 = z := by have := w.1.2; omega
    have hL : (l41_leaves w).card ≤ 2 ^ 0 := by
      calc (l41_leaves w).card ≤ ({w} : Finset (Node z)).card := by
            apply Finset.card_le_card
            intro ℓ hℓ
            rw [l41_mem_leaves] at hℓ
            rw [Finset.mem_singleton]
            exact (l41_leaf_anc hleaf hℓ.2).symm
        _ = 2 ^ 0 := by simp
    refine ⟨hL, fun ht => ?_⟩
    by_cases hwT : w ∈ T
    · exact hmem_case w 0 hw hL hwT
    · exfalso
      obtain ⟨v, hv⟩ := Finset.card_pos.mp ht
      rw [l41_mem_Tw] at hv
      have := l41_leaf_anc hleaf hv.2
      subst this
      exact hwT hv.1
  | succ h ih =>
    intro w hw
    have hw' : (w.1 : ℕ) + 1 < z := by have := w.1.2; omega
    have hc0 : z - 1 - ((l41_child w hw' false).1 : ℕ) = h := by
      rw [l41_child_fst]; omega
    have hc1 : z - 1 - ((l41_child w hw' true).1 : ℕ) = h := by
      rw [l41_child_fst]; omega
    obtain ⟨hL0, hB0⟩ := ih _ hc0
    obtain ⟨hL1, hB1⟩ := ih _ hc1
    have hL : (l41_leaves w).card ≤ 2 ^ (h + 1) := by
      calc (l41_leaves w).card
          ≤ (l41_leaves (l41_child w hw' false) ∪ l41_leaves (l41_child w hw' true)).card := by
            apply Finset.card_le_card
            intro ℓ hℓ
            rw [l41_mem_leaves] at hℓ
            rw [Finset.mem_union, l41_mem_leaves, l41_mem_leaves]
            have hne : w ≠ ℓ := by
              rintro rfl
              have h1 : ((w.1 : ℕ)) = z - 1 := hℓ.1
              omega
            obtain ⟨hw'', b, hb⟩ := l41_step w ℓ hℓ.2 hne
            cases b
            · exact Or.inl ⟨hℓ.1, hb⟩
            · exact Or.inr ⟨hℓ.1, hb⟩
        _ ≤ (l41_leaves (l41_child w hw' false)).card +
              (l41_leaves (l41_child w hw' true)).card := Finset.card_union_le _ _
        _ ≤ 2 ^ h + 2 ^ h := Nat.add_le_add hL0 hL1
        _ = 2 ^ (h + 1) := by ring
    refine ⟨hL, fun ht => ?_⟩
    by_cases hwT : w ∈ T
    · exact hmem_case w (h + 1) hw hL hwT
    · -- decomposition of `T_w`
      set c0 := l41_child w hw' false with hc0def
      set c1 := l41_child w hw' true with hc1def
      have hTw : l41_Tw T w = l41_Tw T c0 ∪ l41_Tw T c1 := by
        ext v
        rw [Finset.mem_union, l41_mem_Tw, l41_mem_Tw, l41_mem_Tw]
        constructor
        · rintro ⟨hv, hwv⟩
          have hne : w ≠ v := by
            rintro rfl
            exact hwT hv
          obtain ⟨hw'', b, hb⟩ := l41_step w v hwv hne
          cases b
          · exact Or.inl ⟨hv, hb⟩
          · exact Or.inr ⟨hv, hb⟩
        · rintro (⟨hv, hcv⟩ | ⟨hv, hcv⟩)
          · exact ⟨hv, l41_anc_trans (l41_anc_child w hw' false) hcv⟩
          · exact ⟨hv, l41_anc_trans (l41_anc_child w hw' true) hcv⟩
      have hdisj : Disjoint (l41_Tw T c0) (l41_Tw T c1) := by
        rw [Finset.disjoint_left]
        intro v h0 h1
        rw [l41_mem_Tw] at h0 h1
        exact l41_child_disjoint w hw' v h0.2 h1.2
      have hcard : (l41_Tw T w).card = (l41_Tw T c0).card + (l41_Tw T c1).card := by
        rw [hTw, Finset.card_union_of_disjoint hdisj]
      have hW : nodeWeight (l41_Tw T w) = nodeWeight (l41_Tw T c0) + nodeWeight (l41_Tw T c1) := by
        rw [hTw]
        apply l41_nodeWeight_union
        rintro ℓ ⟨u, hu, hul⟩ ⟨u', hu', hul'⟩
        rw [l41_mem_Tw] at hu hu'
        exact l41_child_disjoint w hw' ℓ (l41_anc_trans hu.2 hul) (l41_anc_trans hu'.2 hul')
      -- the recursion and the quantities involved
      have hrec := l41_pr_rec q hq01 T w hw'
      set P0 := treePr q (l41_E T c0) with hP0
      set P1 := treePr q (l41_E T c1) with hP1
      have hP0n : 0 ≤ P0 := l41_pr_nonneg q hq01 _
      have hP1n : 0 ≤ P1 := l41_pr_nonneg q hq01 _
      have hP0le : P0 ≤ 1 := l41_pr_le_one q hq01 _
      have hP1le : P1 ≤ 1 := l41_pr_le_one q hq01 _
      set t0 := (l41_Tw T c0).card with ht0
      set t1 := (l41_Tw T c1).card with ht1
      set W0 := nodeWeight (l41_Tw T c0) with hW0
      set W1 := nodeWeight (l41_Tw T c1) with hW1
      -- `D` values
      set Dc := δbar ^ (2 ^ (z - ((w.1 : ℕ) + 1))) with hDc
      have hDc0 : δbar ^ (2 ^ (z - (c0.1 : ℕ))) = Dc := by rw [hc0def, l41_child_fst]
      have hDc1 : δbar ^ (2 ^ (z - (c1.1 : ℕ))) = Dc := by rw [hc1def, l41_child_fst]
      have hDw : δbar ^ (2 ^ (z - (w.1 : ℕ))) = Dc ^ 2 := by
        rw [hDc, ← pow_mul]
        congr 1
        have : z - (w.1 : ℕ) = (z - ((w.1 : ℕ) + 1)) + 1 := by omega
        rw [this, pow_succ]
      have hDcn : 0 ≤ Dc := pow_nonneg hδ0.le _
      have hDc_half : Dc ≤ 1 / 2 := by
        have h1 : Dc ≤ δbar ^ 1 := by
          apply pow_le_pow_of_le_one hδ0.le (by linarith)
          exact Nat.one_le_two_pow
        rw [pow_one] at h1
        linarith
      have hWle : nodeWeight (l41_Tw T w) ≤ 2 ^ (h + 1) :=
        (l41_nodeWeight_le _ w (fun u hu => ((l41_mem_Tw T w u).mp hu).2)).trans hL
      have hDwle := hD_le w _ (h + 1) hw hWle
      rw [hDw] at hDwle ⊢
      rw [hcard, hW]
      rw [hcard] at ht
      have hqw : q w ≤ Dc ^ 2 := by rw [← hDw]; exact (hqv w).2
      have hX0 : 0 ≤ δbar ^ (2 * W0) := pow_nonneg hδ0.le _
      have hX1 : 0 ≤ δbar ^ (2 * W1) := pow_nonneg hδ0.le _
      have hsq : 2 * Dc ^ 2 ≤ Dc := by
        have : Dc * Dc ≤ (1 / 2) * Dc := mul_le_mul_of_nonneg_right hDc_half hDcn
        nlinarith
      rcases Nat.eq_zero_or_pos t0 with h0 | h0 <;> rcases Nat.eq_zero_or_pos t1 with h1 | h1
      · omega
      · -- only the right child carries nodes of `T`
        have hB := hB1 h1
        rw [hDc1] at hB
        have hW0z : W0 = 0 := by
          rw [hW0, Finset.card_eq_zero.mp h0]
          simp [nodeWeight]
        rw [h0, hW0z, zero_add, zero_add]
        have h2 : P0 * P1 ≤ P1 := mul_le_of_le_one_left hP1n hP0le
        linarith
      · -- only the left child carries nodes of `T`
        have hB := hB0 h0
        rw [hDc0] at hB
        have hW1z : W1 = 0 := by
          rw [hW1, Finset.card_eq_zero.mp h1]
          simp [nodeWeight]
        rw [h1, hW1z, add_zero, add_zero]
        have h2 : P0 * P1 ≤ P0 := mul_le_of_le_one_right hP0n hP1le
        linarith
      · -- both children carry nodes of `T`
        have hB0' := hB0 h0
        have hB1' := hB1 h1
        rw [hDc0] at hB0'
        rw [hDc1] at hB1'
        rw [hW] at hDwle
        have e4 : (4 : ℝ) ^ (t0 + t1) = 4 ^ t0 * 4 ^ t1 := pow_add _ _ _
        have e2 : δbar ^ (2 * (W0 + W1)) = δbar ^ (2 * W0) * δbar ^ (2 * W1) := by
          rw [mul_add, pow_add]
        rw [e4, e2]
        rw [e2] at hDwle
        have h40 : (4 : ℝ) ≤ 4 ^ t0 := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ t0 := pow_le_pow_right₀ (by norm_num) h0
        have h41 : (4 : ℝ) ≤ 4 ^ t1 := by
          calc (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ t1 := pow_le_pow_right₀ (by norm_num) h1
        set a0 := δbar ^ (2 * W0) with ha0
        set a1 := δbar ^ (2 * W1) with ha1
        set X0 := (4 : ℝ) ^ t0 / 2 * a0 with hX0def
        set X1 := (4 : ℝ) ^ t1 / 2 * a1 with hX1def
        have hX0n : 0 ≤ X0 := by positivity
        have hX1n : 0 ≤ X1 := by positivity
        have hprod : P0 * P1 ≤ (X0 - Dc) * (X1 - Dc) :=
          mul_le_mul hB0' hB1' hP1n (le_trans hP0n hB0')
        have hexp : (X0 - Dc) * (X1 - Dc) ≤ X0 * X1 + Dc ^ 2 := by
          have e : (X0 - Dc) * (X1 - Dc) = X0 * X1 + Dc ^ 2 - Dc * X0 - Dc * X1 := by ring
          have f0 : 0 ≤ Dc * X0 := mul_nonneg hDcn hX0n
          have f1 : 0 ≤ Dc * X1 := mul_nonneg hDcn hX1n
          linarith
        have hgoal : (4 : ℝ) ^ t0 * 4 ^ t1 / 2 * (a0 * a1) = 2 * (X0 * X1) := by
          rw [hX0def, hX1def]; ring
        rw [hgoal]
        have hpos : 0 ≤ a0 * a1 := mul_nonneg hX0 hX1
        have h16 : (4 : ℝ) * 4 ≤ 4 ^ t0 * 4 ^ t1 :=
          mul_le_mul h40 h41 (by norm_num) (by positivity)
        have hXX : 4 * (a0 * a1) ≤ X0 * X1 := by
          have e : X0 * X1 = (4 ^ t0 * 4 ^ t1 / 4) * (a0 * a1) := by
            rw [hX0def, hX1def]; ring
          rw [e]
          have h4 : (4 : ℝ) ≤ 4 ^ t0 * 4 ^ t1 / 4 := by linarith
          exact mul_le_mul_of_nonneg_right h4 hpos
        linarith

theorem solution (z : ℕ) (q : Node z → ℝ) (δbar : ℝ) (hq : TreeHyp q δbar)
    (T : Finset (Node z)) (hT : IsTreeAntichain T) :
    treePr q (AllCorrupted T) ≤ 4 ^ T.card * δbar ^ (2 * nodeWeight T) ∧
    ((∀ v ∈ T, v.IsLeaf) → treePr q (AllCorrupted T) ≤ (2 * δbar) ^ (2 * T.card)) := by
  classical
  obtain ⟨hδ0, hδ1, hqv⟩ := hq
  have hq01 : ∀ v, 0 ≤ q v ∧ q v ≤ 1 := fun v =>
    ⟨(hqv v).1, (hqv v).2.trans (pow_le_one₀ hδ0.le (by linarith))⟩
  -- `X_v ∈ {1, 2}` iff some ancestor-or-self of `v` failed
  have hX : ∀ (ω : Node z → Bool) (v : Node z),
      (Xval ω v = 1 ∨ Xval ω v = 2) ↔ ∃ u, Node.AncOrSelf u v ∧ ω u = true := by
    intro ω v
    unfold Xval
    constructor
    · intro hx
      by_cases h1 : ∃ u, Node.StrictAnc u v ∧ ω u = true
      · obtain ⟨u, hu, hωu⟩ := h1
        exact ⟨u, hu.1, hωu⟩
      · rw [if_neg h1] at hx
        by_cases h2 : ω v = true
        · exact ⟨v, l41_anc_refl v, h2⟩
        · rw [if_neg h2] at hx
          simp at hx
    · rintro ⟨u, hu, hωu⟩
      by_cases h1 : ∃ u, Node.StrictAnc u v ∧ ω u = true
      · rw [if_pos h1]
        right; rfl
      · rw [if_neg h1]
        by_cases huv : u = v
        · subst huv
          rw [if_pos hωu]
          left; rfl
        · exact absurd ⟨u, ⟨hu, huv⟩, hωu⟩ h1
  have hA : treePr q (AllCorrupted T) ≤ 4 ^ T.card * δbar ^ (2 * nodeWeight T) := by
    rcases Nat.eq_zero_or_pos T.card with hT0 | hTpos
    · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      subst hTe
      have h1 : treePr q (AllCorrupted (∅ : Finset (Node z))) = 1 := by
        rw [← l41_pr_true q]
        apply l41_pr_congr q
        intro ω
        simp [AllCorrupted]
      rw [h1]
      simp [nodeWeight]
    · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hTpos
      have hz : 0 < z := lt_of_le_of_lt (Nat.zero_le _) v0.1.2
      let root : Node z := ⟨⟨0, hz⟩, fun k => Fin.elim0 k⟩
      have hroot : ∀ v : Node z, Node.AncOrSelf root v :=
        fun v => ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      have hTw : l41_Tw T root = T := by
        ext v
        rw [l41_mem_Tw]
        exact ⟨fun h => h.1, fun h => ⟨h, hroot v⟩⟩
      have hEq : treePr q (AllCorrupted T) = treePr q (l41_E T root) := by
        apply l41_pr_congr q
        intro ω
        constructor
        · intro hAC v hv _
          obtain ⟨u, hu, hωu⟩ := (hX ω v).mp (hAC v hv)
          exact ⟨u, hroot u, hu, hωu⟩
        · intro hE v hv
          obtain ⟨u, _, hu, hωu⟩ := hE v hv (hroot v)
          exact (hX ω v).mpr ⟨u, hu, hωu⟩
      obtain ⟨_, hB⟩ := l41_main q δbar ⟨hδ0, hδ1, hqv⟩ T hT (z - 1 - 0) root rfl
      have hb := hB (by rw [hTw]; exact hTpos)
      rw [hTw] at hb
      rw [hEq]
      have hD0 : 0 ≤ δbar ^ (2 ^ (z - (root.1 : ℕ))) := pow_nonneg hδ0.le _
      have hXn : 0 ≤ (4 : ℝ) ^ T.card * δbar ^ (2 * nodeWeight T) := by positivity
      linarith
  refine ⟨hA, fun hleaf => ?_⟩
  have hW : nodeWeight T = T.card := by
    unfold nodeWeight
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, u, hu, hul⟩
      have hu1 : ((u.1 : ℕ)) = z - 1 := hleaf u hu
      have hl1 : ((ℓ.1 : ℕ)) = z - 1 := hl
      have : u = ℓ := l41_anc_eq_of_depth hul (by rw [hu1, hl1])
      rw [← this]
      exact hu
    · intro hℓ
      exact ⟨hleaf ℓ hℓ, ℓ, hℓ, l41_anc_refl ℓ⟩
  calc treePr q (AllCorrupted T) ≤ 4 ^ T.card * δbar ^ (2 * nodeWeight T) := hA
    _ = (2 * δbar) ^ (2 * T.card) := by
      rw [hW, pow_mul, pow_mul, mul_pow]
      norm_num
      exact (mul_pow _ _ _).symm
