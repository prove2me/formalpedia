-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.proposition_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:11.552895+00:00
-- url     : https://prove2.me/submissions/b48d05bc-9e26-4c61-9803-3ee516c36a64

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto
import Theorems.hex_c8.hex_2d.Thm_CommThresholdPR_StrongConverse_lemma_4_1
import Theorems.hex_4a.hex_b0.Thm_CommThresholdPR_StrongConverse_lemma_5_1
import Theorems.hex_e5.hex_a4.Thm_CommThresholdPR_StrongConverse_lemma_6_2
import Theorems.hex_86.hex_1f.Thm_CommThresholdPR_StrongConverse_lemma_4_3

-- ===== inlined module P7_Ops =====

/-! # CT.P7_Ops — operational infimum helpers (owner P7) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

theorem p7_opInf_eq (S : Set ℝ) (h1 : S.Nonempty) (h2 : BddBelow S) :
    operationalInf S = sInf S := by
  unfold operationalInf
  simp [h1, h2]

section
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem p7_errSet_bdd (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ) :
    BddBelow {e | ∃ π : Protocol X Y A B, π.info μ ≤ R ∧ e = protocolError g μ π} := by
  refine ⟨0, ?_⟩
  rintro e ⟨π, -, rfl⟩
  exact protocolError_nonneg g π μ

theorem p7_icSet_bdd (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (ε : ℝ) :
    BddBelow {c | ∃ π : Protocol X Y A B, protocolError g μ π ≤ ε ∧ c = π.info μ} := by
  refine ⟨0, ?_⟩
  rintro c ⟨π, -, rfl⟩
  exact info_nonneg π μ

theorem p7_errSet_ne (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (π : Protocol X Y A B) (h : π.info μ ≤ R) :
    ({e | ∃ π : Protocol X Y A B, π.info μ ≤ R ∧ e = protocolError g μ π} : Set ℝ).Nonempty :=
  ⟨_, π, h, rfl⟩

theorem p7_icSet_ne (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (ε : ℝ)
    (π : Protocol X Y A B) (h : protocolError g μ π ≤ ε) :
    ({c | ∃ π : Protocol X Y A B, protocolError g μ π ≤ ε ∧ c = π.info μ} : Set ℝ).Nonempty :=
  ⟨_, π, h, rfl⟩

theorem p7_errorAtRate_le (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (π : Protocol X Y A B) (h : π.info μ ≤ R) :
    errorAtRate g μ R ≤ protocolError g μ π := by
  unfold errorAtRate
  rw [p7_opInf_eq _ (p7_errSet_ne g μ R π h) (p7_errSet_bdd g μ R)]
  exact csInf_le (p7_errSet_bdd g μ R) ⟨π, h, rfl⟩

theorem p7_ic_le (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (ε : ℝ)
    (π : Protocol X Y A B) (h : protocolError g μ π ≤ ε) :
    informationComplexity g μ ε ≤ π.info μ := by
  unfold informationComplexity
  rw [p7_opInf_eq _ (p7_icSet_ne g μ ε π h) (p7_icSet_bdd g μ ε)]
  exact csInf_le (p7_icSet_bdd g μ ε) ⟨π, h, rfl⟩

/-- Lower bound for `errorAtRate` given a nonempty protocol set. -/
theorem p7_le_errorAtRate (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R c : ℝ)
    (π0 : Protocol X Y A B) (h0 : π0.info μ ≤ R)
    (h : ∀ π : Protocol X Y A B, π.info μ ≤ R → c ≤ protocolError g μ π) :
    c ≤ errorAtRate g μ R := by
  unfold errorAtRate
  rw [p7_opInf_eq _ (p7_errSet_ne g μ R π0 h0) (p7_errSet_bdd g μ R)]
  refine le_csInf ⟨_, π0, h0, rfl⟩ ?_
  rintro e ⟨π, hπ, rfl⟩
  exact h π hπ

/-- Approximation property of `errorAtRate`. -/
theorem p7_exists_lt_errorAtRate (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (π0 : Protocol X Y A B) (h0 : π0.info μ ≤ R) (c : ℝ) (hc : errorAtRate g μ R < c) :
    ∃ π : Protocol X Y A B, π.info μ ≤ R ∧ protocolError g μ π < c := by
  unfold errorAtRate at hc
  rw [p7_opInf_eq _ (p7_errSet_ne g μ R π0 h0) (p7_errSet_bdd g μ R)] at hc
  obtain ⟨e, ⟨π, hπ, rfl⟩, he⟩ := exists_lt_of_csInf_lt (p7_errSet_ne g μ R π0 h0) hc
  exact ⟨π, hπ, he⟩

end

section
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

theorem p7_errorAtRate_nonneg (g : TotalRelation X Y A B) (μ : PMF (X × Y)) (R : ℝ)
    (hR : 0 ≤ R) : 0 ≤ errorAtRate g μ R := by
  obtain ⟨a, b⟩ : Nonempty ((X → A) × (Y → B)) := inferInstance
  have hc := leaf_protocol_cost (X := X) (Y := Y) a b
  refine p7_le_errorAtRate g μ R 0 (DecisionTree.leaf a b).protocol ?_
    (fun π _ => protocolError_nonneg g π μ)
  rw [info_eq_zero_of_cost_eq_zero _ hc]; exact hR

end
end CommThresholdPR.StrongConverse

-- ===== inlined module P7_Fix =====

/-! # CT.P7_Fix — fixing the randomness of a protocol (owner P7) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

section
variable {X Y A B : Type}

/-- Output law of a private-coin tree. -/
def p7_out : BinaryTree X Y A B → X → Y → PMF (A × B)
  | .leaf a b, x, y => (a x).bind fun a' => (b y).map fun b' => (a', b')
  | .alice bit l r, x, y => (bit x).bind fun v => if v then p7_out r x y else p7_out l x y
  | .bob bit l r, x, y => (bit y).bind fun v => if v then p7_out r x y else p7_out l x y

theorem p7_run_map_snd (t : BinaryTree X Y A B) (x : X) (y : Y) :
    (t.run x y).map Prod.snd = p7_out t x y := by
  induction t with
  | leaf a b =>
    simp only [BinaryTree.run, p7_out, PMF.map_bind, PMF.map_comp]
    rfl
  | alice bit l r ihl ihr =>
    simp only [BinaryTree.run, p7_out, PMF.map_bind, PMF.map_comp]
    congr 1; funext v
    cases v <;> simp [Function.comp_def, ihl, ihr]
  | bob bit l r ihl ihr =>
    simp only [BinaryTree.run, p7_out, PMF.map_bind, PMF.map_comp]
    congr 1; funext v
    cases v <;> simp [Function.comp_def, ihl, ihr]

theorem p7_finiteRun_map_snd (t : BinaryTree X Y A B) (x : X) (y : Y) :
    (t.finiteRun x y).map Prod.snd = p7_out t x y := by
  rw [← p7_run_map_snd, BinaryTree.finiteRun, PMF.map_comp]
  rfl

theorem p7_randomize_run (d : DecisionTree X Y A B) (x : X) (y : Y) :
    d.randomize.run x y = PMF.pure (d.run x y) := by
  induction d with
  | leaf a b => simp [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_map]
  | alice f l r ihl ihr =>
    simp only [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_bind]
    cases f x <;> simp [ihl, ihr, PMF.pure_map]
  | bob f l r ihl ihr =>
    simp only [DecisionTree.randomize, BinaryTree.run, DecisionTree.run, PMF.pure_bind]
    cases f y <;> simp [ihl, ihr, PMF.pure_map]

theorem p7_fixing_mem_support {d : DecisionTree X Y A B} {t : BinaryTree X Y A B}
    (h : IsFixing d t) (x : X) (y : Y) : d.run x y ∈ (t.run x y).support := by
  induction h with
  | leaf a b pa pb ha hb =>
    simp only [DecisionTree.run, BinaryTree.run, PMF.mem_support_bind_iff, PMF.support_map,
      Set.mem_image]
    exact ⟨a x, ha x, b y, hb y, rfl⟩
  | alice f pf l r pl pr hf hl hr ihl ihr =>
    simp only [DecisionTree.run, BinaryTree.run, PMF.mem_support_bind_iff, PMF.support_map,
      Set.mem_image]
    refine ⟨f x, hf x, ?_⟩
    cases hfx : f x
    · exact ⟨l.run x y, by simpa using ihl, rfl⟩
    · exact ⟨r.run x y, by simpa using ihr, rfl⟩
  | bob f pf l r pl pr hf hl hr ihl ihr =>
    simp only [DecisionTree.run, BinaryTree.run, PMF.mem_support_bind_iff, PMF.support_map,
      Set.mem_image]
    refine ⟨f y, hf y, ?_⟩
    cases hfy : f y
    · exact ⟨l.run x y, by simpa using ihl, rfl⟩
    · exact ⟨r.run x y, by simpa using ihr, rfl⟩

theorem p7_length_le_height (t : BinaryTree X Y A B) (x : X) (y : Y)
    (z : List Bool × A × B) (hz : z ∈ (t.run x y).support) : z.1.length ≤ t.height := by
  induction t generalizing z with
  | leaf a b =>
    simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
    obtain ⟨_, _, _, _, rfl⟩ := hz
    simp [BinaryTree.height]
  | alice bit l r ihl ihr =>
    simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
    obtain ⟨v, _, w, hw, rfl⟩ := hz
    cases v
    · have := ihl w (by simpa using hw); simp [BinaryTree.height]; omega
    · have := ihr w (by simpa using hw); simp [BinaryTree.height]; omega
  | bob bit l r ihl ihr =>
    simp only [BinaryTree.run, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
    obtain ⟨v, _, w, hw, rfl⟩ := hz
    cases v
    · have := ihl w (by simpa using hw); simp [BinaryTree.height]; omega
    · have := ihr w (by simpa using hw); simp [BinaryTree.height]; omega

theorem p7_count_isSome (h : ℕ) (l : List Bool) (hl : l.length ≤ h) :
    (Finset.univ.filter fun i : Fin (h + 1) => (l[i.val]?).isSome).card = l.length := by
  have hm : (Finset.univ.filter fun i : Fin (h + 1) => (l[i.val]?).isSome).map Fin.valEmbedding =
      Finset.range l.length := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range, isSome_getElem?]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hm, Finset.card_range]


theorem p7_cost_le_of_fixed [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (π : Protocol X Y A B) (d : DecisionTree X Y A B) (h : π.fixed d) :
    d.protocol.cost ≤ π.cost := by
  obtain ⟨r, hr, hfix⟩ := h
  conv_lhs => unfold Protocol.cost
  refine Finset.sup_le fun xy _ => Finset.sup_le fun r' _ => Finset.sup_le fun z _ => ?_
  split_ifs with hc
  · have hz : z = ((fun i => (d.run xy.1 xy.2).1[i.val]?), (d.run xy.1 xy.2).2) := by
      have h2 := hc.2
      change ((d.randomize.run xy.1 xy.2).map _) z ≠ 0 at h2
      rw [p7_randomize_run, PMF.pure_map] at h2
      exact (PMF.mem_support_pure_iff _ _).1 ((PMF.mem_support_iff _ _).2 h2)
    subst hz
    have hlen1 : (d.run xy.1 xy.2).1.length ≤ d.randomize.height :=
      p7_length_le_height d.randomize xy.1 xy.2 _ (by rw [p7_randomize_run]; simp)
    have hmem := p7_fixing_mem_support hfix xy.1 xy.2
    have hlen2 : (d.run xy.1 xy.2).1.length ≤ (π.tree r).height :=
      p7_length_le_height _ _ _ _ hmem
    have e1 := p7_count_isSome _ _ hlen1
    simp only at e1 ⊢
    erw [e1]
    have hz' : (π.tree r).finiteRun xy.1 xy.2
        ((fun i : Fin ((π.tree r).height + 1) => (d.run xy.1 xy.2).1[i.val]?),
          (d.run xy.1 xy.2).2) ≠ 0 := by
      rw [← PMF.mem_support_iff, BinaryTree.finiteRun, PMF.mem_support_map_iff]
      exact ⟨_, hmem, rfl⟩
    unfold Protocol.cost
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ xy))
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ r))
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ
      (((fun i : Fin ((π.tree r).height + 1) => (d.run xy.1 xy.2).1[i.val]?),
          (d.run xy.1 xy.2).2) : (π.tree r).Trace × A × B)))
    simp only
    rw [if_pos ⟨hr, hz'⟩, p7_count_isSome _ _ hlen2]
  · exact Nat.zero_le _


/-- Real indicator of a proposition. -/
def p7_ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

theorem p7_ind_nonneg (P : Prop) : 0 ≤ p7_ind P := by
  unfold p7_ind; split_ifs <;> norm_num

/-- Average is at most the maximum over the support. -/
theorem p7_exists_supp_ge {α : Type} [Fintype α] (q : PMF α) (f : α → ℝ) :
    ∃ c ∈ q.support, ∑ a, (q a).toReal * f a ≤ f c := by
  classical
  obtain ⟨a0, ha0⟩ := q.support_nonempty
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun a => a ∈ q.support) f
    ⟨a0, by simpa using ha0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmax
  refine ⟨c, hc, ?_⟩
  calc ∑ a, (q a).toReal * f a ≤ ∑ a, (q a).toReal * f c := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ q.support
        · exact mul_le_mul_of_nonneg_left (hmax a ha) ENNReal.toReal_nonneg
        · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    _ = f c := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]

variable [Fintype A] [Fintype B]

/-- Success value of a private-coin tree at a fixed input. -/
def p7_val (F : X → Y → A → B → Prop) (t : BinaryTree X Y A B) (x : X) (y : Y) : ℝ :=
  prob (p7_out t x y) (fun ab => F x y ab.1 ab.2)

theorem p7_val_leaf (F : X → Y → A → B → Prop) (pa : X → PMF A) (pb : Y → PMF B) (x : X)
    (y : Y) : p7_val F (.leaf pa pb) x y =
      ∑ a', (pa x a').toReal * ∑ b', (pb y b').toReal * p7_ind (F x y a' b') := by
  classical
  unfold p7_val p7_out
  rw [prob_bind]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [prob_map, prob_def]
  congr 1
  refine Finset.sum_congr rfl fun b' _ => ?_
  unfold p7_ind
  split_ifs <;> simp

theorem p7_val_alice (F : X → Y → A → B → Prop) (bit : X → PMF Bool) (l r : BinaryTree X Y A B)
    (x : X) (y : Y) : p7_val F (.alice bit l r) x y =
      (bit x false).toReal * p7_val F l x y + (bit x true).toReal * p7_val F r x y := by
  unfold p7_val
  conv_lhs => unfold p7_out
  rw [prob_bind, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

theorem p7_val_bob (F : X → Y → A → B → Prop) (bit : Y → PMF Bool) (l r : BinaryTree X Y A B)
    (x : X) (y : Y) : p7_val F (.bob bit l r) x y =
      (bit y false).toReal * p7_val F l x y + (bit y true).toReal * p7_val F r x y := by
  unfold p7_val
  conv_lhs => unfold p7_out
  rw [prob_bind, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

variable [Fintype X] [Fintype Y]

/-- Fixing lemma: some fixing does at least as well as the randomized tree, for any
nonnegative input weight. -/
theorem p7_fix (F : X → Y → A → B → Prop) : ∀ (t : BinaryTree X Y A B) (w : X → Y → ℝ),
    (∀ x y, 0 ≤ w x y) → ∃ d : DecisionTree X Y A B, IsFixing d t ∧
      ∑ x, ∑ y, w x y * p7_val F t x y ≤
        ∑ x, ∑ y, w x y * p7_ind (F x y (d.run x y).2.1 (d.run x y).2.2) := by
  intro t
  induction t with
  | leaf pa pb =>
    intro w hw
    -- choose Alice's outputs
    let G : X → A → ℝ := fun x a' =>
      ∑ y, w x y * ∑ b', (pb y b').toReal * p7_ind (F x y a' b')
    have hA : ∀ x, ∃ c ∈ (pa x).support, ∑ a', (pa x a').toReal * G x a' ≤ G x c :=
      fun x => p7_exists_supp_ge (pa x) (G x)
    choose a ha haG using hA
    let K : Y → B → ℝ := fun y b' => ∑ x, w x y * p7_ind (F x y (a x) b')
    have hB : ∀ y, ∃ c ∈ (pb y).support, ∑ b', (pb y b').toReal * K y b' ≤ K y c :=
      fun y => p7_exists_supp_ge (pb y) (K y)
    choose b hb hbK using hB
    refine ⟨.leaf a b, IsFixing.leaf a b pa pb ha hb, ?_⟩
    calc ∑ x, ∑ y, w x y * p7_val F (.leaf pa pb) x y
        = ∑ x, ∑ a', (pa x a').toReal * G x a' := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [p7_val_leaf, G, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun b' _ => ?_
          ring
      _ ≤ ∑ x, G x (a x) := Finset.sum_le_sum fun x _ => haG x
      _ = ∑ y, ∑ b', (pb y b').toReal * K y b' := by
          simp only [G, K, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ ∑ y, K y (b y) := Finset.sum_le_sum fun y _ => hbK y
      _ = _ := by
          simp only [K, DecisionTree.run]
          rw [Finset.sum_comm]
  | alice bit l r ihl ihr =>
    intro w hw
    obtain ⟨d0, hd0, h0⟩ := ihl (fun x y => w x y * (bit x false).toReal)
      (fun x y => mul_nonneg (hw x y) ENNReal.toReal_nonneg)
    obtain ⟨d1, hd1, h1⟩ := ihr (fun x y => w x y * (bit x true).toReal)
      (fun x y => mul_nonneg (hw x y) ENNReal.toReal_nonneg)
    let H : X → Bool → ℝ := fun x v =>
      ∑ y, w x y * p7_ind (F x y (if v then d1.run x y else d0.run x y).2.1
        (if v then d1.run x y else d0.run x y).2.2)
    have hC : ∀ x, ∃ c ∈ (bit x).support, ∑ v, (bit x v).toReal * H x v ≤ H x c :=
      fun x => p7_exists_supp_ge (bit x) (H x)
    choose f hf hfH using hC
    refine ⟨.alice f d0 d1, IsFixing.alice f bit d0 d1 l r hf hd0 hd1, ?_⟩
    calc ∑ x, ∑ y, w x y * p7_val F (.alice bit l r) x y
        = ∑ x, ∑ y, w x y * (bit x false).toReal * p7_val F l x y +
          ∑ x, ∑ y, w x y * (bit x true).toReal * p7_val F r x y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [p7_val_alice]; ring
      _ ≤ ∑ x, ∑ y, w x y * (bit x false).toReal *
            p7_ind (F x y (d0.run x y).2.1 (d0.run x y).2.2) +
          ∑ x, ∑ y, w x y * (bit x true).toReal *
            p7_ind (F x y (d1.run x y).2.1 (d1.run x y).2.2) := add_le_add h0 h1
      _ = ∑ x, ∑ v, (bit x v).toReal * H x v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_bool]
          simp only [H, if_true, Bool.false_eq_true, if_false, Finset.mul_sum]
          rw [add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ ≤ ∑ x, H x (f x) := Finset.sum_le_sum fun x _ => hfH x
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [H, DecisionTree.run]
  | bob bit l r ihl ihr =>
    intro w hw
    obtain ⟨d0, hd0, h0⟩ := ihl (fun x y => w x y * (bit y false).toReal)
      (fun x y => mul_nonneg (hw x y) ENNReal.toReal_nonneg)
    obtain ⟨d1, hd1, h1⟩ := ihr (fun x y => w x y * (bit y true).toReal)
      (fun x y => mul_nonneg (hw x y) ENNReal.toReal_nonneg)
    let H : Y → Bool → ℝ := fun y v =>
      ∑ x, w x y * p7_ind (F x y (if v then d1.run x y else d0.run x y).2.1
        (if v then d1.run x y else d0.run x y).2.2)
    have hC : ∀ y, ∃ c ∈ (bit y).support, ∑ v, (bit y v).toReal * H y v ≤ H y c :=
      fun y => p7_exists_supp_ge (bit y) (H y)
    choose f hf hfH using hC
    refine ⟨.bob f d0 d1, IsFixing.bob f bit d0 d1 l r hf hd0 hd1, ?_⟩
    calc ∑ x, ∑ y, w x y * p7_val F (.bob bit l r) x y
        = ∑ x, ∑ y, w x y * (bit y false).toReal * p7_val F l x y +
          ∑ x, ∑ y, w x y * (bit y true).toReal * p7_val F r x y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [p7_val_bob]; ring
      _ ≤ ∑ x, ∑ y, w x y * (bit y false).toReal *
            p7_ind (F x y (d0.run x y).2.1 (d0.run x y).2.2) +
          ∑ x, ∑ y, w x y * (bit y true).toReal *
            p7_ind (F x y (d1.run x y).2.1 (d1.run x y).2.2) := add_le_add h0 h1
      _ = ∑ y, ∑ v, (bit y v).toReal * H y v := by
          rw [Finset.sum_comm (f := fun x y => w x y * (bit y false).toReal * _),
            Finset.sum_comm (f := fun x y => w x y * (bit y true).toReal * _),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Fintype.sum_bool]
          simp only [H, if_true, Bool.false_eq_true, if_false, Finset.mul_sum]
          rw [add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ ∑ y, H y (f y) := Finset.sum_le_sum fun y _ => hfH y
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [DecisionTree.run]


theorem p7_success_tree (g' : TotalRelation X Y A B) (T : BinaryTree X Y A B)
    (μ : PMF (X × Y)) :
    1 - lawError g' (T.law μ) = ∑ x, ∑ y, (μ (x, y)).toReal * p7_val g'.accepts T x y := by
  unfold lawError
  rw [prob_not, sub_sub_cancel, BinaryTree.law, prob_bind, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [prob_map, p7_val, ← p7_finiteRun_map_snd, prob_map]

theorem p7_det_success (g' : TotalRelation X Y A B) (d : DecisionTree X Y A B)
    (μ : PMF (X × Y)) :
    prob μ (fun xy => g'.accepts xy.1 xy.2 (d.run xy.1 xy.2).2.1 (d.run xy.1 xy.2).2.2) =
      ∑ x, ∑ y, (μ (x, y)).toReal *
        p7_ind (g'.accepts x y (d.run x y).2.1 (d.run x y).2.2) := by
  classical
  rw [prob_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold p7_ind
  split_ifs <;> simp

/-- Fixing the public and private randomness preserves the success probability. -/
theorem p7_exists_fixing (g' : TotalRelation X Y A B) (π : Protocol X Y A B)
    (μ : PMF (X × Y)) : ∃ d : DecisionTree X Y A B, π.fixed d ∧
      1 - protocolError g' μ π ≤
        prob μ (fun xy => g'.accepts xy.1 xy.2 (d.run xy.1 xy.2).2.1 (d.run xy.1 xy.2).2.2) := by
  obtain ⟨c, hc, hcv⟩ := p7_exists_supp_ge π.publicLaw
    (fun r => 1 - lawError g' ((π.tree r).law μ))
  obtain ⟨d, hd, hdv⟩ := p7_fix g'.accepts (π.tree c) (fun x y => (μ (x, y)).toReal)
    (fun _ _ => ENNReal.toReal_nonneg)
  refine ⟨d, ⟨c, (PMF.mem_support_iff _ _).1 hc, hd⟩, ?_⟩
  have h1 : 1 - protocolError g' μ π =
      ∑ r, (π.publicLaw r).toReal * (1 - lawError g' ((π.tree r).law μ)) := by
    rw [protocolError_eq_sum]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, pmf_sum_toReal]
  rw [h1, p7_det_success]
  refine hcv.trans ?_
  rw [p7_success_tree]
  exact hdv

end
end CommThresholdPR.StrongConverse

-- ===== inlined module P71 =====

/-! # CT.P71 — milestone `proposition_7_1` (local name `ct_proposition_7_1`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution {n : ℕ} (hn : 0 < n)
    (g : TotalRelation X Y A B) (μ : PMF (X × Y))
    (piN : Protocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (R p ε : ℝ) (hR : 0 ≤ R) (hcost : (piN.cost : ℝ) ≤ n * R)
    (hp : p = 1 - protocolError (repeated g n) (inputPower μ n) piN)
    (hp0 : 0 < p) (hε : 0 < ε) (hε1 : ε < 1) (hδ : delta n p ≤ 1 / 2) :
    (∃ e : Extraction X Y A B n,
      e.g = g ∧ e.μ = μ ∧ piN.fixed e.tree ∧ e.Setup R p ε) ∧
    (∀ e : Extraction X Y A B n,
      e.g = g → e.μ = μ → piN.fixed e.tree → e.Setup R p ε →
      (let C := (e.simulation hn).info μ
       C ≤ R + (2 + logOutput A B / (-Real.logb 2 (1 - ε))) *
         Real.logb 2 (1 / p) / n +
           2 * logInput X Y * delta n p + 4 * WildeQIT.binaryEntropy (delta n p) ∧
       (C ≤ R → errorAtRate g μ R ≤ ε + delta n p) ∧
       (R < C → errorAtRate g μ R ≤ ε + delta n p +
         2 * (1 - R / C) * Real.sqrt (Real.log 2 *
           (R + (2 + logOutput A B / (-Real.logb 2 (1 - ε))) *
             Real.logb 2 (1 / p) / n))))) := by
  have hK : Real.logb 2 (1 / p) / n * (2 + logOutput A B / (-Real.logb 2 (1 - ε))) =
      (2 + logOutput A B / (-Real.logb 2 (1 - ε))) * Real.logb 2 (1 / p) / n := by ring
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hfix, hsucc⟩ := p7_exists_fixing (repeated g n) piN (inputPower μ n)
    rw [← hp] at hsucc
    have hp1 : p ≤ 1 := by
      rw [hp]; linarith [protocolError_nonneg (repeated g n) piN (inputPower μ n)]
    let e0 : Extraction X Y A B n := ⟨μ, g, d, ∅⟩
    have hs0 : p ≤ prob e0.P (fun z => ∀ i, e0.wins i z) := hsucc
    obtain ⟨S, hS1, hS2, hS3⟩ := lemma_4_1 hn e0 p ε hp0 hp1 hε hε1 hs0
    refine ⟨⟨μ, g, d, S⟩, rfl, rfl, hfix, hR, hp0, hp1, hε, hε1, ?_, hs0, hS1, hS2, hS3⟩
    exact (Nat.cast_le.mpr (p7_cost_le_of_fixed piN d hfix)).trans hcost
  · intro e hg hμ _ hsetup
    subst hg hμ
    have h51 := lemma_5_1 hn e R p ε hsetup hδ
    have h43 := lemma_4_3 hn e R p ε hsetup
    obtain ⟨σ, -, hσi, hσe⟩ := lemma_6_2 hn e R p ε hsetup
    rw [hK] at hσe
    intro C
    refine ⟨?_, ?_, ?_⟩
    · have := h51.2
      have := h43.2.2.1
      rw [hK] at this
      show (e.simulation hn).info e.μ ≤ _
      linarith
    · intro hC
      have := p7_errorAtRate_le e.g e.μ R (e.simulation hn) hC
      linarith [h51.1, h43.1]
    · intro hRC
      have hCpos : 0 < C := lt_of_le_of_lt hR hRC
      have ha0 : 0 ≤ R / C := div_nonneg hR hCpos.le
      have ha1 : R / C ≤ 1 := (div_le_one hCpos).2 hRC.le
      set αN : NNReal := ⟨R / C, ha0⟩ with hαN
      have hαN1 : αN ≤ 1 := by
        rw [← NNReal.coe_le_coe]; exact ha1
      have hcoe : (αN : ℝ) = R / C := rfl
      have hinfo : (publicMix (e.simulation hn) σ αN hαN1).info e.μ ≤ R := by
        rw [publicMix_info, hcoe, hσi]
        show R / C * C + (1 - R / C) * 0 ≤ R
        rw [div_mul_cancel₀ R hCpos.ne']; simp
      have h1 := p7_errorAtRate_le e.g e.μ R _ hinfo
      rw [publicMix_error, hcoe] at h1
      have he1 : protocolError e.g e.μ (e.simulation hn) ≤ ε + delta n p := by
        linarith [h51.1, h43.1]
      have hb1 := mul_le_mul_of_nonneg_left he1 ha0
      have hb2 := mul_le_mul_of_nonneg_left hσe (sub_nonneg.2 ha1)
      nlinarith
