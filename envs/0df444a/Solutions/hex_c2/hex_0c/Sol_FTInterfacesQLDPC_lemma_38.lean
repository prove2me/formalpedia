-- Prove2me | solution 1 for FTInterfacesQLDPC.lemma_38
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:31.289491+00:00
-- url     : https://prove2.me/submissions/1189f2a0-f5ba-45e6-91b2-d3e84ed6837e

import Mathlib
import Definitions.hex_41.hex_a4.Def_FTInterfacesQLDPC_FailureTree

open FTInterfacesQLDPC

/-! ### Ancestry on the nodes of the tree -/

lemma l38_anc_refl {z : ℕ} (v : Node z) : Node.AncOrSelf v v := ⟨le_rfl, fun _ _ _ => rfl⟩

lemma l38_anc_trans {z : ℕ} {u v w : Node z} (h1 : Node.AncOrSelf u v)
    (h2 : Node.AncOrSelf v w) : Node.AncOrSelf u w := by
  refine ⟨h1.1.trans h2.1, fun k hk1 hk2 => ?_⟩
  have hk3 : k < (v.1 : ℕ) := lt_of_lt_of_le hk1 h1.1
  rw [h1.2 k hk1 hk3, h2.2 k hk3 hk2]

lemma l38_node_ext {z : ℕ} {u v : Node z} (h1 : (u.1 : ℕ) = v.1)
    (h2 : ∀ (k : ℕ) (hu : k < (u.1 : ℕ)) (hv : k < (v.1 : ℕ)), u.2 ⟨k, hu⟩ = v.2 ⟨k, hv⟩) :
    u = v := by
  obtain ⟨⟨a, ha⟩, f⟩ := u
  obtain ⟨⟨b, hb⟩, g⟩ := v
  simp only at h1
  subst h1
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext k
  exact h2 k.1 k.2 k.2

lemma l38_anc_eq_of_depth {z : ℕ} {u v : Node z} (h : Node.AncOrSelf u v)
    (hd : (u.1 : ℕ) = v.1) : u = v :=
  l38_node_ext hd (fun k hu hv => h.2 k hu hv)

lemma l38_anc_antisymm {z : ℕ} {u v : Node z} (h1 : Node.AncOrSelf u v)
    (h2 : Node.AncOrSelf v u) : u = v :=
  l38_anc_eq_of_depth h1 (le_antisymm h1.1 h2.1)

/-- The child of `w` in direction `b`. -/
def l38_child {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) : Node z :=
  ⟨⟨(w.1 : ℕ) + 1, hw⟩, Fin.snoc (α := fun _ => Bool) w.2 b⟩

lemma l38_child_fst {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) :
    ((l38_child w hw b).1 : ℕ) = (w.1 : ℕ) + 1 := rfl

lemma l38_child_bit_lt {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) (k : ℕ)
    (hk : k < (w.1 : ℕ)) (hk' : k < ((l38_child w hw b).1 : ℕ)) :
    (l38_child w hw b).2 ⟨k, hk'⟩ = w.2 ⟨k, hk⟩ := by
  simp [l38_child, Fin.snoc, hk]
  rfl

lemma l38_child_bit_eq {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool)
    (hk' : (w.1 : ℕ) < ((l38_child w hw b).1 : ℕ)) :
    (l38_child w hw b).2 ⟨w.1, hk'⟩ = b := by
  simp [l38_child, Fin.snoc]

lemma l38_anc_child {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool) :
    Node.AncOrSelf w (l38_child w hw b) := by
  refine ⟨by simp [l38_child], fun k hk1 hk2 => ?_⟩
  rw [l38_child_bit_lt w hw b k hk1 hk2]

lemma l38_bit_of_child_anc {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool)
    (v : Node z) (h : Node.AncOrSelf (l38_child w hw b) v) (hv : (w.1 : ℕ) < (v.1 : ℕ)) :
    v.2 ⟨w.1, hv⟩ = b := by
  have hk' : (w.1 : ℕ) < ((l38_child w hw b).1 : ℕ) := by simp [l38_child]
  rw [← h.2 (w.1 : ℕ) hk' hv, l38_child_bit_eq w hw b hk']

lemma l38_depth_lt_of_child_anc {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (b : Bool)
    (v : Node z) (h : Node.AncOrSelf (l38_child w hw b) v) : (w.1 : ℕ) < (v.1 : ℕ) := by
  have := h.1
  rw [l38_child_fst] at this
  omega

lemma l38_child_disjoint {z : ℕ} (w : Node z) (hw : (w.1 : ℕ) + 1 < z) (v : Node z)
    (h0 : Node.AncOrSelf (l38_child w hw false) v)
    (h1 : Node.AncOrSelf (l38_child w hw true) v) : False := by
  have hv := l38_depth_lt_of_child_anc w hw false v h0
  have e0 := l38_bit_of_child_anc w hw false v h0 hv
  have e1 := l38_bit_of_child_anc w hw true v h1 hv
  rw [e0] at e1
  exact Bool.false_ne_true e1

lemma l38_step {z : ℕ} (w v : Node z) (h : Node.AncOrSelf w v) (hne : w ≠ v) :
    ∃ hw : (w.1 : ℕ) + 1 < z, ∃ b, Node.AncOrSelf (l38_child w hw b) v := by
  have hlt : (w.1 : ℕ) < (v.1 : ℕ) := by
    rcases lt_or_eq_of_le h.1 with h' | h'
    · exact h'
    · exact absurd (l38_anc_eq_of_depth h h') hne
  have hw : (w.1 : ℕ) + 1 < z := by have := v.1.2; omega
  refine ⟨hw, v.2 ⟨w.1, hlt⟩, ?_, ?_⟩
  · rw [l38_child_fst]; omega
  · intro k hk1 hk2
    have hk1' : k < (w.1 : ℕ) + 1 := by rw [l38_child_fst] at hk1; exact hk1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk1' with hk | hk
    · rw [l38_child_bit_lt w hw _ k hk hk1]
      exact h.2 k hk hk2
    · subst hk
      rw [l38_child_bit_eq]

lemma l38_leaf_anc {z : ℕ} {w v : Node z} (hw : (w.1 : ℕ) + 1 = z) (h : Node.AncOrSelf w v) :
    w = v := by
  apply l38_anc_eq_of_depth h
  have := v.1.2
  have := h.1
  omega

/-! ### Probabilities of events of the failure process -/

lemma l38_pw_nonneg {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (ω : Node z → Bool) : 0 ≤ patternWeight q ω := by
  unfold patternWeight
  apply Finset.prod_nonneg
  intro v _
  split_ifs <;> linarith [hq v]

lemma l38_pr_nonneg {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (A : (Node z → Bool) → Prop) : 0 ≤ treePr q A := by
  unfold treePr
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact l38_pw_nonneg q hq ω
  · exact le_rfl

lemma l38_pr_mono {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    {A B : (Node z → Bool) → Prop} (h : ∀ ω, A ω → B ω) : treePr q A ≤ treePr q B := by
  unfold treePr
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · rw [if_pos ha, if_pos (h ω ha)]
  · rw [if_neg ha]
    split_ifs
    · exact l38_pw_nonneg q hq ω
    · exact le_rfl

lemma l38_pr_congr {z : ℕ} (q : Node z → ℝ) {A B : (Node z → Bool) → Prop}
    (h : ∀ ω, A ω ↔ B ω) : treePr q A = treePr q B := by
  have : A = B := funext fun ω => propext (h ω)
  rw [this]

lemma l38_pr_or {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (A B : (Node z → Bool) → Prop) :
    treePr q (fun ω => A ω ∨ B ω) ≤ treePr q A + treePr q B := by
  unfold treePr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have := l38_pw_nonneg q hq ω
  by_cases ha : A ω
  · rw [if_pos (Or.inl ha), if_pos ha]
    split_ifs <;> linarith
  · by_cases hb : B ω
    · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb]
      linarith
    · rw [if_neg (by tauto), if_neg ha, if_neg hb]
      linarith

lemma l38_sum_pw {z : ℕ} (q : Node z → ℝ) : ∑ ω : Node z → Bool, patternWeight q ω = 1 := by
  classical
  unfold patternWeight
  rw [← Fintype.prod_sum (fun (v : Node z) (b : Bool) => if b then q v else 1 - q v)]
  simp

lemma l38_pr_true {z : ℕ} (q : Node z → ℝ) : treePr q (fun _ => True) = 1 := by
  unfold treePr
  simp only [if_true]
  exact l38_sum_pw q

lemma l38_pr_le_one {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (A : (Node z → Bool) → Prop) : treePr q A ≤ 1 :=
  (l38_pr_mono q hq (fun _ _ => trivial)).trans_eq (l38_pr_true q)

lemma l38_pr_node {z : ℕ} (q : Node z → ℝ) (w : Node z) :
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

lemma l38_pr_indep {z : ℕ} (q : Node z → ℝ) (S : Node z → Prop) [DecidablePred S]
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
    rw [← Finset.sum_mul_sum, l38_sum_pw, mul_one]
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

/-! ### Ancestors `v^{(-b)}` -/

lemma l38_anc_depth {z : ℕ} (b : ℕ) (v : Node z) : ((Node.anc b v).1 : ℕ) = (v.1 : ℕ) - b := rfl

lemma l38_anc_le_self {z : ℕ} (b : ℕ) (v : Node z) : Node.AncOrSelf (Node.anc b v) v :=
  ⟨Nat.sub_le _ _, fun _ _ _ => rfl⟩

lemma l38_anc_unique {z : ℕ} {u1 u2 v : Node z} (h1 : Node.AncOrSelf u1 v)
    (h2 : Node.AncOrSelf u2 v) (hd : (u1.1 : ℕ) = u2.1) : u1 = u2 :=
  l38_node_ext hd (fun k hk1 hk2 => by
    rw [h1.2 k hk1 (lt_of_lt_of_le hk1 h1.1), h2.2 k hk2 (lt_of_lt_of_le hk2 h2.1)])

lemma l38_eq_anc {z : ℕ} {u v : Node z} (h : Node.AncOrSelf u v) :
    u = Node.anc ((v.1 : ℕ) - u.1) v :=
  l38_anc_unique h (l38_anc_le_self _ v) (by rw [l38_anc_depth]; have := h.1; omega)

lemma l38_anc_zero {z : ℕ} (v : Node z) : Node.anc 0 v = v :=
  l38_anc_eq_of_depth (l38_anc_le_self 0 v) (by rw [l38_anc_depth]; omega)

lemma l38_anc_anc_le {z : ℕ} (v : Node z) {b b' : ℕ} (hbb : b ≤ b') :
    Node.AncOrSelf (Node.anc b' v) (Node.anc b v) :=
  ⟨by rw [l38_anc_depth, l38_anc_depth]; omega, fun _ _ _ => rfl⟩

lemma l38_strict_depth {z : ℕ} {u v : Node z} (h : Node.StrictAnc u v) : (u.1 : ℕ) < v.1 := by
  rcases lt_or_eq_of_le h.1.1 with h' | h'
  · exact h'
  · exact absurd (l38_anc_eq_of_depth h.1 h') h.2

/-! ### The index `f(v)` -/

lemma l38_fIndex_mem {z : ℕ} (T : Finset (Node z)) (hT : IsTreeAntichain T) (hcard : 1 < T.card)
    (v : Node z) (hv : v ∈ T) :
    0 < fIndex T v ∧ fIndex T v ≤ (v.1 : ℕ) ∧ (Sset T (fIndex T v) v).card < T.card - 1 := by
  classical
  have hy : 0 < (v.1 : ℕ) := by
    by_contra h0
    push Not at h0
    have hv0 : (v.1 : ℕ) = 0 := by omega
    have hsub : T ⊆ {v} := by
      intro v' hv'
      rw [Finset.mem_singleton]
      by_contra hne
      exact hT v' hv' v hv hne ⟨by rw [hv0]; exact Nat.zero_le _,
        fun k hk _ => absurd hk (by rw [hv0]; exact Nat.not_lt_zero k)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hmem : (v.1 : ℕ) ∈ {b | 0 < b ∧ b ≤ (v.1 : ℕ) ∧ (Sset T b v).card < T.card - 1} := by
    refine ⟨hy, le_rfl, ?_⟩
    have hempty : Sset T (v.1 : ℕ) v = ∅ := by
      unfold Sset
      rw [Finset.filter_eq_empty_iff]
      intro v' _ hn
      apply hn
      refine ⟨by rw [l38_anc_depth]; omega, fun k hk _ => ?_⟩
      rw [l38_anc_depth] at hk
      omega
    rw [hempty, Finset.card_empty]
    omega
  have := Nat.sInf_mem ⟨_, hmem⟩
  exact this

lemma l38_private {z : ℕ} (T : Finset (Node z)) (hT : IsTreeAntichain T) (hcard : 1 < T.card)
    (v : Node z) (hv : v ∈ T) (b : ℕ) (hb : b < fIndex T v) (v' : Node z) (hv' : v' ∈ T)
    (h : Node.AncOrSelf (Node.anc b v) v') : v' = v := by
  classical
  by_contra hne
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    rw [l38_anc_zero] at h
    exact hT v' hv' v hv hne h
  · have hfy := (l38_fIndex_mem T hT hcard v hv).2.1
    have hnot := Nat.notMem_of_lt_sInf hb
    have hS : ¬ (Sset T b v).card < T.card - 1 := by
      intro hlt
      exact hnot ⟨hbpos, by omega, hlt⟩
    have hsub : Sset T b v ⊆ (T.erase v).erase v' := by
      intro x hx
      unfold Sset at hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, ?_, hx.1⟩
      · rintro rfl
        exact hx.2 h
      · rintro rfl
        exact hx.2 (l38_anc_le_self b x)
    have h1 := Finset.card_le_card hsub
    have h2 : ((T.erase v).erase v').card = T.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hv'⟩), Finset.card_erase_of_mem hv]
      omega
    omega

/-! ### Further probability facts -/

lemma l38_pr_node_and {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) (x : Node z)
    (B : (Node z → Bool) → Prop) (hB : ∀ ω, B (Function.update ω x true) → B ω) :
    treePr q (fun ω => ω x = true ∧ B ω) ≤ q x * treePr q B := by
  classical
  have hupd : ∀ ω : Node z → Bool, ω x = true → Function.update ω x true = ω := by
    intro ω hx
    funext u
    by_cases hu : u = x
    · subst hu
      simp [hx]
    · simp [hu]
  have h1 : treePr q (fun ω => ω x = true ∧ B ω) =
      treePr q (fun ω => ω x = true ∧ B (Function.update ω x true)) := by
    apply l38_pr_congr
    intro ω
    constructor
    · rintro ⟨hx, hb⟩
      exact ⟨hx, by rw [hupd ω hx]; exact hb⟩
    · rintro ⟨hx, hb⟩
      exact ⟨hx, by rw [hupd ω hx] at hb; exact hb⟩
  rw [h1, l38_pr_indep q (fun u => u = x) (fun ω => ω x = true)
    (fun ω => B (Function.update ω x true)), l38_pr_node]
  · apply mul_le_mul_of_nonneg_left _ (hq x).1
    exact l38_pr_mono q hq (fun ω h => hB ω h)
  · intro ω ω' h
    rw [h x rfl]
  · intro ω ω' h
    have : Function.update ω x true = Function.update ω' x true := by
      funext u
      by_cases hu : u = x
      · subst hu
        simp
      · simp [hu, h u hu]
    rw [this]

lemma l38_pr_biUnion {z : ℕ} (q : Node z → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) {ι : Type*}
    (s : Finset ι) (A : ι → (Node z → Bool) → Prop) :
    treePr q (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, treePr q (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : treePr q (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) = 0 := by
      unfold treePr
      simp
    rw [this, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc treePr q (fun ω => ∃ i ∈ insert a s, A i ω)
        = treePr q (fun ω => A a ω ∨ ∃ i ∈ s, A i ω) := by
          apply l38_pr_congr
          intro ω
          simp [Finset.mem_insert]
      _ ≤ treePr q (A a) + treePr q (fun ω => ∃ i ∈ s, A i ω) := l38_pr_or q hq _ _
      _ ≤ _ := by linarith [ih]

lemma l38_geom (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (n : ℕ) :
    ∑ b ∈ Finset.range n, a ^ (2 ^ b) ≤ 2 * a := by
  have key : ∀ b : ℕ, a ^ (2 ^ b) ≤ a * (1 / 2) ^ b := by
    intro b
    have h1 : b < 2 ^ b := Nat.lt_two_pow_self
    calc a ^ (2 ^ b) = a * a ^ (2 ^ b - 1) := by
          rw [← pow_succ']
          congr 1
          omega
      _ ≤ a * (1 / 2) ^ (2 ^ b - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha1 _) ha0
      _ ≤ a * (1 / 2) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) ha0
  calc ∑ b ∈ Finset.range n, a ^ (2 ^ b) ≤ ∑ b ∈ Finset.range n, a * (1 / 2) ^ b :=
        Finset.sum_le_sum (fun b _ => key b)
    _ = a * ∑ b ∈ Finset.range n, (1 / 2 : ℝ) ^ b := by rw [Finset.mul_sum]
    _ ≤ a * 2 := by
        apply mul_le_mul_of_nonneg_left _ ha0
        rw [geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) n]
        have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith
    _ = 2 * a := by ring

lemma l38_anc_sum {z : ℕ} (q : Node z → ℝ) (δbar : ℝ) (hq : TreeHyp q δbar) (v : Node z)
    (m : ℕ) (hm : m ≤ (v.1 : ℕ) + 1) :
    ∑ b ∈ Finset.range m, q (Node.anc b v) ≤ 2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) := by
  obtain ⟨hδ0, hδ1, hqv⟩ := hq
  set a := δbar ^ (2 ^ (z - (v.1 : ℕ))) with ha
  have ha0 : 0 ≤ a := pow_nonneg hδ0.le _
  have ha1 : a ≤ 1 / 2 := by
    have : a ≤ δbar ^ 1 :=
      pow_le_pow_of_le_one hδ0.le (by linarith) Nat.one_le_two_pow
    rw [pow_one] at this
    linarith
  calc ∑ b ∈ Finset.range m, q (Node.anc b v) ≤ ∑ b ∈ Finset.range m, a ^ (2 ^ b) := by
        apply Finset.sum_le_sum
        intro b hb
        have hb' : b ≤ (v.1 : ℕ) := by
          rw [Finset.mem_range] at hb
          omega
        have h1 := (hqv (Node.anc b v)).2
        rw [l38_anc_depth] at h1
        calc q (Node.anc b v) ≤ δbar ^ (2 ^ (z - ((v.1 : ℕ) - b))) := h1
          _ = a ^ (2 ^ b) := by
            rw [ha, ← pow_mul, ← pow_add]
            congr 2
            have := v.1.2
            omega
    _ ≤ 2 * a := l38_geom a ha0 ha1 m

/-! ### The main statement -/

open Classical in
theorem solution (z : ℕ) (q : Node z → ℝ) (δbar : ℝ) (hq : TreeHyp q δbar)
    (T : Finset (Node z)) (hT : IsTreeAntichain T) (S : Finset (Node z)) :
    (1 < T.card → ∀ v ∈ T, ∃ b₀ : ℕ, b₀ < fIndex T v ∧
      treeCondPr q (AllCorrupted T) (AllZero S) ≤
        2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) *
          treeCondPr q (AllCorrupted (T.erase v))
            (AllZero (S ∪ Finset.univ.filter fun u =>
              Node.StrictAnc u (Node.anc b₀ v))) +
        treeCondPr q
          (AllCorrupted ((T.filter fun v' => ¬ Node.AncOrSelf (Node.anc (fIndex T v) v) v') ∪
            {Node.anc (fIndex T v) v}))
          (AllZero S)) ∧
    (T.card = 1 → ∀ v ∈ T,
      treeCondPr q (AllCorrupted {v}) (AllZero S) ≤ 2 * δbar ^ (2 ^ (z - (v.1 : ℕ)))) := by
  classical
  have hq' := hq
  obtain ⟨hδ0, hδ1, hqv⟩ := hq'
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
        · exact ⟨v, l38_anc_refl v, h2⟩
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
  have hX0 : ∀ (ω : Node z → Bool) (v : Node z),
      Xval ω v = 0 ↔ ¬ ∃ u, Node.AncOrSelf u v ∧ ω u = true := by
    intro ω v
    rw [← hX ω v]
    unfold Xval
    split_ifs <;> simp
  -- `AllZero` only gets harder with more failures
  have hZmono : ∀ (S' : Finset (Node z)) (x : Node z) (ω : Node z → Bool),
      AllZero S' (Function.update ω x true) → AllZero S' ω := by
    intro S' x ω h u hu
    have h1 := h u hu
    rw [hX0] at h1 ⊢
    rintro ⟨u', hu', hωu'⟩
    apply h1
    refine ⟨u', hu', ?_⟩
    by_cases hx : u' = x
    · subst hx
      simp
    · rw [Function.update_of_ne hx]
      exact hωu'
  -- conditional probabilities are nonnegative
  have hcond_nonneg : ∀ A E : (Node z → Bool) → Prop, 0 ≤ treeCondPr q A E := by
    intro A E
    unfold treeCondPr
    exact div_nonneg (l38_pr_nonneg q hq01 _) (l38_pr_nonneg q hq01 _)
  -- the ancestors of `v` that failed
  have hanc_of : ∀ (ω : Node z → Bool) (v : Node z), (∃ u, Node.AncOrSelf u v ∧ ω u = true) →
      ∃ b ∈ Finset.range ((v.1 : ℕ) + 1), ω (Node.anc b v) = true := by
    rintro ω v ⟨u, hu, hωu⟩
    refine ⟨(v.1 : ℕ) - u.1, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · rw [← l38_eq_anc hu]
      exact hωu
  constructor
  · intro hcard v hv
    obtain ⟨hf0, hfy, _⟩ := l38_fIndex_mem T hT hcard v hv
    set f := fIndex T v with hfdef
    set E : (Node z → Bool) → Prop := AllZero S with hEdef
    set A' : (Node z → Bool) → Prop := AllCorrupted (T.erase v) with hA'def
    set T' : Finset (Node z) :=
      (T.filter fun v' => ¬ Node.AncOrSelf (Node.anc f v) v') ∪ {Node.anc f v} with hT'def
    set F : ℕ → (Node z → Bool) → Prop := fun b =>
      AllZero (S ∪ Finset.univ.filter fun u => Node.StrictAnc u (Node.anc b v)) with hFdef
    set g : ℕ → ℝ := fun b => treeCondPr q A' (F b) with hgdef
    obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.range f) g
      ⟨0, by rw [Finset.mem_range]; exact hf0⟩
    refine ⟨b₀, Finset.mem_range.mp hb₀, ?_⟩
    -- decomposition of the event
    have hdec : ∀ ω, AllCorrupted T ω ∧ E ω →
        (∃ b ∈ Finset.range f, ω (Node.anc b v) = true ∧ (A' ω ∧ F b ω)) ∨
          (AllCorrupted T' ω ∧ E ω) := by
      rintro ω ⟨hAC, hE⟩
      obtain ⟨b1, hb1, hωb1⟩ := hanc_of ω v ((hX ω v).mp (hAC v hv))
      set B := (Finset.range ((v.1 : ℕ) + 1)).filter (fun b => ω (Node.anc b v) = true) with hB
      have hBne : B.Nonempty := ⟨b1, Finset.mem_filter.mpr ⟨hb1, hωb1⟩⟩
      set bs := B.max' hBne with hbs
      have hbsB : bs ∈ B := Finset.max'_mem B hBne
      rw [Finset.mem_filter, Finset.mem_range] at hbsB
      by_cases hlt : bs < f
      · left
        refine ⟨bs, Finset.mem_range.mpr hlt, hbsB.2, ?_, ?_⟩
        · intro v' hv'
          exact hAC v' (Finset.mem_of_mem_erase hv')
        · intro u hu
          rw [Finset.mem_union, Finset.mem_filter] at hu
          rcases hu with hu | ⟨_, hu⟩
          · exact hE u hu
          · rw [hX0]
            rintro ⟨u', hu'u, hωu'⟩
            have hu'v : Node.AncOrSelf u' v :=
              l38_anc_trans hu'u (l38_anc_trans hu.1 (l38_anc_le_self bs v))
            have hdu := l38_strict_depth hu
            rw [l38_anc_depth] at hdu
            have hdu' := hu'u.1
            have hb'B : (v.1 : ℕ) - u'.1 ∈ B := by
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              rw [← l38_eq_anc hu'v]
              exact hωu'
            have := Finset.le_max' B _ hb'B
            rw [← hbs] at this
            omega
      · right
        refine ⟨?_, hE⟩
        intro v' hv'
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hv'
        rcases hv' with ⟨hv'T, _⟩ | hv'w
        · exact hAC v' hv'T
        · rw [hv'w, hX]
          refine ⟨Node.anc bs v, ?_, hbsB.2⟩
          exact l38_anc_anc_le v (by omega)
    -- the probability of the event
    have hP : treePr q (fun ω => AllCorrupted T ω ∧ E ω) ≤
        (∑ b ∈ Finset.range f, q (Node.anc b v) * treePr q (fun ω => A' ω ∧ F b ω)) +
          treePr q (fun ω => AllCorrupted T' ω ∧ E ω) := by
      calc treePr q (fun ω => AllCorrupted T ω ∧ E ω)
          ≤ treePr q (fun ω => (∃ b ∈ Finset.range f, ω (Node.anc b v) = true ∧ (A' ω ∧ F b ω)) ∨
              (AllCorrupted T' ω ∧ E ω)) := l38_pr_mono q hq01 hdec
        _ ≤ treePr q (fun ω => ∃ b ∈ Finset.range f, ω (Node.anc b v) = true ∧ (A' ω ∧ F b ω)) +
              treePr q (fun ω => AllCorrupted T' ω ∧ E ω) := l38_pr_or q hq01 _ _
        _ ≤ (∑ b ∈ Finset.range f,
                treePr q (fun ω => ω (Node.anc b v) = true ∧ (A' ω ∧ F b ω))) +
              treePr q (fun ω => AllCorrupted T' ω ∧ E ω) := by
            have := l38_pr_biUnion q hq01 (Finset.range f)
              (fun b ω => ω (Node.anc b v) = true ∧ (A' ω ∧ F b ω))
            linarith
        _ ≤ _ := by
            have : ∀ b ∈ Finset.range f,
                treePr q (fun ω => ω (Node.anc b v) = true ∧ (A' ω ∧ F b ω)) ≤
                  q (Node.anc b v) * treePr q (fun ω => A' ω ∧ F b ω) := by
              intro b hb
              apply l38_pr_node_and q hq01 (Node.anc b v) (fun ω => A' ω ∧ F b ω)
              rintro ω ⟨hA, hF⟩
              refine ⟨?_, hZmono _ _ ω hF⟩
              intro v' hv'
              have h1 := (hX _ v').mp (hA v' hv')
              rw [hX]
              obtain ⟨u, hu, hωu⟩ := h1
              refine ⟨u, hu, ?_⟩
              by_cases hux : u = Node.anc b v
              · exfalso
                rw [hux] at hu
                have := l38_private T hT hcard v hv b (Finset.mem_range.mp hb) v'
                  (Finset.mem_of_mem_erase hv') hu
                exact (Finset.mem_erase.mp hv').1 this
              · rw [Function.update_of_ne hux] at hωu
                exact hωu
            have := Finset.sum_le_sum this
            linarith
    -- each conditional term
    set PE := treePr q E with hPE
    have hPEn : 0 ≤ PE := l38_pr_nonneg q hq01 _
    have hterm : ∀ b ∈ Finset.range f, treePr q (fun ω => A' ω ∧ F b ω) ≤ g b * PE := by
      intro b _
      have hFE : treePr q (F b) ≤ PE := by
        apply l38_pr_mono q hq01
        intro ω hF u hu
        exact hF u (Finset.mem_union_left _ hu)
      have hAF : treePr q (fun ω => A' ω ∧ F b ω) ≤ treePr q (F b) :=
        l38_pr_mono q hq01 (fun ω h => h.2)
      have hAFn : 0 ≤ treePr q (fun ω => A' ω ∧ F b ω) := l38_pr_nonneg q hq01 _
      have hgb : g b = treePr q (fun ω => A' ω ∧ F b ω) / treePr q (F b) := rfl
      rcases eq_or_lt_of_le (l38_pr_nonneg q hq01 (F b)) with h0 | hpos
      · rw [← h0] at hAF
        have : treePr q (fun ω => A' ω ∧ F b ω) = 0 := le_antisymm hAF hAFn
        rw [this]
        exact mul_nonneg (hcond_nonneg _ _) hPEn
      · have e : treePr q (fun ω => A' ω ∧ F b ω) = g b * treePr q (F b) := by
          rw [hgb, div_mul_cancel₀ _ hpos.ne']
        rw [e]
        exact mul_le_mul_of_nonneg_left hFE (hcond_nonneg _ _)
    have hsum : (∑ b ∈ Finset.range f, q (Node.anc b v) * treePr q (fun ω => A' ω ∧ F b ω)) ≤
        2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) * g b₀ * PE := by
      calc (∑ b ∈ Finset.range f, q (Node.anc b v) * treePr q (fun ω => A' ω ∧ F b ω))
          ≤ ∑ b ∈ Finset.range f, q (Node.anc b v) * (g b₀ * PE) := by
            apply Finset.sum_le_sum
            intro b hb
            apply mul_le_mul_of_nonneg_left _ (hq01 _).1
            exact (hterm b hb).trans (mul_le_mul_of_nonneg_right (hmax b hb) hPEn)
        _ = (∑ b ∈ Finset.range f, q (Node.anc b v)) * (g b₀ * PE) := by
            rw [Finset.sum_mul]
        _ ≤ 2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) * (g b₀ * PE) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hcond_nonneg _ _) hPEn)
            exact l38_anc_sum q δbar hq v f (by omega)
        _ = 2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) * g b₀ * PE := by ring
    -- divide by `Pr(E)`
    show treePr q (fun ω => AllCorrupted T ω ∧ E ω) / PE ≤
      2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) * g b₀ +
        treePr q (fun ω => AllCorrupted T' ω ∧ E ω) / PE
    rcases eq_or_lt_of_le hPEn with h0 | hpos
    · rw [← h0, div_zero, div_zero, add_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hδ0.le _)) (hcond_nonneg _ _)
    · rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
      linarith
  · intro _ v _
    set E : (Node z → Bool) → Prop := AllZero S with hEdef
    set PE := treePr q E with hPE
    have hPEn : 0 ≤ PE := l38_pr_nonneg q hq01 _
    have hP : treePr q (fun ω => AllCorrupted {v} ω ∧ E ω) ≤
        2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) * PE := by
      calc treePr q (fun ω => AllCorrupted {v} ω ∧ E ω)
          ≤ treePr q (fun ω => ∃ b ∈ Finset.range ((v.1 : ℕ) + 1),
              ω (Node.anc b v) = true ∧ E ω) := by
            apply l38_pr_mono q hq01
            rintro ω ⟨hAC, hE⟩
            obtain ⟨b, hb, hωb⟩ :=
              hanc_of ω v ((hX ω v).mp (hAC v (Finset.mem_singleton_self v)))
            exact ⟨b, hb, hωb, hE⟩
        _ ≤ ∑ b ∈ Finset.range ((v.1 : ℕ) + 1),
              treePr q (fun ω => ω (Node.anc b v) = true ∧ E ω) := l38_pr_biUnion q hq01 _ _
        _ ≤ ∑ b ∈ Finset.range ((v.1 : ℕ) + 1), q (Node.anc b v) * PE := by
            apply Finset.sum_le_sum
            intro b _
            exact l38_pr_node_and q hq01 (Node.anc b v) E (fun ω h => hZmono _ _ ω h)
        _ = (∑ b ∈ Finset.range ((v.1 : ℕ) + 1), q (Node.anc b v)) * PE := by
            rw [Finset.sum_mul]
        _ ≤ 2 * δbar ^ (2 ^ (z - (v.1 : ℕ))) * PE := by
            apply mul_le_mul_of_nonneg_right _ hPEn
            exact l38_anc_sum q δbar hq v _ le_rfl
    show treePr q (fun ω => AllCorrupted {v} ω ∧ E ω) / PE ≤ 2 * δbar ^ (2 ^ (z - (v.1 : ℕ)))
    rcases eq_or_lt_of_le hPEn with h0 | hpos
    · rw [← h0, div_zero]
      exact mul_nonneg (by norm_num) (pow_nonneg hδ0.le _)
    · rw [div_le_iff₀ hpos]
      exact hP
