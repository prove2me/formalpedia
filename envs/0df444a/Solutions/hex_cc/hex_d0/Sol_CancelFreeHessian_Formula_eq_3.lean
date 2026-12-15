-- Prove2me | solution 1 for CancelFreeHessian.Formula.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:26:37.597054+00:00
-- url     : https://prove2.me/submissions/70d15dfc-b4dc-4029-987f-c8f65824d034

import Mathlib
import Definitions.hex_01.hex_dd.Def_CancelFreeHessian_Formula_Graph
import Definitions.hex_5a.hex_da.Def_CancelFreeHessian_Formula_Tree

open Classical
open CancelFreeHessian.Formula

namespace P2M43

variable {n : ℕ} (D : Dag n)

def rank : Node → ℕ
  | .gate k => 2 * k + 1
  | .leaf ℓ => 2 * ℓ.1

lemma child_cases (v : ℕ) (κ : Fin 2) :
    (D.IsOp (D.slot v κ) ∧ D.child v κ = .gate (D.slot v κ)) ∨
      (¬ D.IsOp (D.slot v κ) ∧ D.child v κ = .leaf (v, κ)) := by
  unfold Dag.child; split_ifs with h <;> simp [h]

lemma slot_lt (hW : D.WellFormed) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    D.slot v κ < v := by
  obtain ⟨p, q, h⟩ := hop
  have := hW.2 v hv p q h
  unfold Dag.slot; rw [h]; fin_cases κ <;> simp <;> omega

lemma childOf_rank (hW : D.WellFormed) {u w : Node} (h : D.ChildOf u w) : rank u < rank w := by
  obtain ⟨v, κ, rfl, hv, hop, rfl⟩ := h
  rcases child_cases D v κ with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> simp [rank]
  have := slot_lt D hW hv hop κ; omega

lemma below_rank (hW : D.WellFormed) {u w : Node} (h : D.Below u w) : rank u ≤ rank w := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact ih.trans (childOf_rank D hW h2).le

lemma below_eq_or_lt (hW : D.WellFormed) {u w : Node} (h : D.Below u w) :
    u = w ∨ rank u < rank w := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨z, h1, h2⟩
  · exact Or.inl h.symm
  · exact Or.inr ((below_rank D hW h1).trans_lt (childOf_rank D hW h2))

lemma not_childOf_leaf {u : Node} {ℓ : ℕ × Fin 2} : ¬ D.ChildOf u (.leaf ℓ) := by
  rintro ⟨v, κ, h, -⟩; cases h

lemma below_leaf {u : Node} {ℓ : ℕ × Fin 2} : D.Below u (.leaf ℓ) ↔ u = .leaf ℓ := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨z, -, h2⟩
    · exact h.symm
    · exact absurd h2 (not_childOf_leaf D)
  · rintro rfl; exact Relation.ReflTransGen.refl

lemma childOf_child {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    D.ChildOf (D.child v κ) (.gate v) := ⟨v, κ, rfl, hv, hop, rfl⟩

lemma outDeg_ge_two (p : ℕ) (j1 j2 : ℕ) (κ1 κ2 : Fin 2) (hne : (j1, κ1) ≠ (j2, κ2))
    (h1 : j1 < D.size ∧ D.IsOp j1 ∧ D.slot j1 κ1 = p)
    (h2 : j2 < D.size ∧ D.IsOp j2 ∧ D.slot j2 κ2 = p) : 2 ≤ D.outDeg p := by
  unfold Dag.outDeg
  rw [← Finset.sum_product (s := Finset.range D.size) (t := (Finset.univ : Finset (Fin 2)))
    (f := fun x : ℕ × Fin 2 => if D.IsOp x.1 ∧ D.slot x.1 x.2 = p then 1 else 0)]
  have hsub : ({(j1, κ1), (j2, κ2)} : Finset (ℕ × Fin 2)) ⊆ Finset.range D.size ×ˢ Finset.univ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h1.1, h2.1]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_pair hne]
  simp [h1.2.1, h1.2.2, h2.2.1, h2.2.2]

lemma child_inj (hF : D.IsScalarFormula) {v1 v2 : ℕ} {κ1 κ2 : Fin 2}
    (hv1 : v1 < D.size) (hop1 : D.IsOp v1) (hv2 : v2 < D.size) (hop2 : D.IsOp v2)
    (h : D.child v1 κ1 = D.child v2 κ2) : v1 = v2 ∧ κ1 = κ2 := by
  rcases child_cases D v1 κ1 with ⟨ho1, e1⟩ | ⟨ho1, e1⟩ <;>
    rcases child_cases D v2 κ2 with ⟨ho2, e2⟩ | ⟨ho2, e2⟩ <;> rw [e1, e2] at h
  · simp only [Node.gate.injEq] at h
    by_contra hne
    have hne' : (v1, κ1) ≠ (v2, κ2) := by
      intro he; simp only [Prod.mk.injEq] at he; exact hne he
    have hlt := slot_lt D hF.1 hv1 hop1 κ1
    have := outDeg_ge_two D (D.slot v1 κ1) v1 v2 κ1 κ2 hne' ⟨hv1, hop1, rfl⟩ ⟨hv2, hop2, h.symm⟩
    have := hF.2.2.2 _ (by omega) ho1
    omega
  · cases h
  · cases h
  · simp only [Node.leaf.injEq, Prod.mk.injEq] at h; exact h

lemma parent_unique (hF : D.IsScalarFormula) {u w1 w2 : Node} (h1 : D.ChildOf u w1)
    (h2 : D.ChildOf u w2) : w1 = w2 := by
  obtain ⟨v1, κ1, rfl, hv1, hop1, e1⟩ := h1
  obtain ⟨v2, κ2, rfl, hv2, hop2, e2⟩ := h2
  rw [(child_inj D hF hv1 hop1 hv2 hop2 (e1.trans e2.symm)).1]

lemma chain (hF : D.IsScalarFormula) {x a b : Node} (ha : D.Below x a) (hb : D.Below x b) :
    D.Below a b ∨ D.Below b a := by
  induction ha using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact Or.inl hb
  | head hxp hpa ih =>
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨p', h1, h2⟩
    · exact Or.inr (Relation.ReflTransGen.head hxp hpa)
    · rw [parent_unique D hF hxp h1] at ih
      exact ih h2

lemma siblings (hF : D.IsScalarFormula) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v)
    {κ1 κ2 : Fin 2} (hne : κ1 ≠ κ2) {x : Node} (h1 : D.Below x (D.child v κ1))
    (h2 : D.Below x (D.child v κ2)) : False := by
  have key : ∀ κa κb : Fin 2, κa ≠ κb → D.Below (D.child v κa) (D.child v κb) → False := by
    intro κa κb hab h
    rcases Relation.ReflTransGen.cases_head h with he | ⟨p, hc, hp⟩
    · exact hab (child_inj D hF hv hop hv hop he).2
    · have := parent_unique D hF hc (childOf_child D hv hop κa)
      subst this
      have r1 := below_rank D hF.1 hp
      have r2 := childOf_rank D hF.1 (childOf_child D hv hop κb)
      omega
  rcases chain D hF h1 h2 with h | h
  · exact key _ _ hne h
  · exact key _ _ hne.symm h

/-! tval lemmas -/

variable (c : ℕ → ℝ) (φ : ℕ → ℝ × ℝ → ℝ) (y : ℕ × Fin 2 → ℝ)

lemma slot0 {k p q : ℕ} (h : D.gate k = .op p q) : D.slot k 0 = p := by
  unfold Dag.slot; rw [h]; simp
lemma slot1 {k p q : ℕ} (h : D.gate k = .op p q) : D.slot k 1 = q := by
  unfold Dag.slot; rw [h]; simp

lemma slotval (ov : Node → Option ℝ) (k : ℕ) (κ : Fin 2) :
    (if D.IsOp (D.slot k κ) then D.tval c φ y ov (D.slot k κ)
      else (ov (.leaf (k, κ))).getD (D.leafVal c y (k, κ))) =
    D.nodeVal c φ y ov (D.child k κ) := by
  unfold Dag.child; split_ifs <;> rfl

lemma tval_op (hW : D.WellFormed) (ov : Node → Option ℝ) {k : ℕ} (hk : k < D.size)
    (hop : D.IsOp k) :
    D.tval c φ y ov k = (ov (.gate k)).getD
      (φ k (D.nodeVal c φ y ov (D.child k 0), D.nodeVal c φ y ov (D.child k 1))) := by
  obtain ⟨p, q, h⟩ := hop
  have hpq := hW.2 k hk p q h
  rw [Dag.tval]
  simp only [h]
  rw [dif_pos hpq, ← slotval, ← slotval, slot0 D h, slot1 D h]

lemma tval_nonop (ov : Node → Option ℝ) {k : ℕ} (hop : ¬ D.IsOp k) :
    D.tval c φ y ov k = (ov (.gate k)).getD 0 := by
  rw [Dag.tval]
  cases h : D.gate k with
  | input i => simp
  | const => simp
  | op p q => exact absurd ⟨p, q, h⟩ hop

lemma nodeVal_of_some (ov : Node → Option ℝ) (u : Node) (t : ℝ) (h : ov u = some t) :
    D.nodeVal c φ y ov u = t := by
  cases u with
  | gate k => simp only [Dag.nodeVal]; rw [Dag.tval, h]; rfl
  | leaf ℓ => simp [Dag.nodeVal, h]

lemma tval_agree (hW : D.WellFormed) (ov ov' : Node → Option ℝ) :
    ∀ k, k < D.size → (∀ w, D.Below w (.gate k) → ov w = ov' w) →
      D.tval c φ y ov k = D.tval c φ y ov' k := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih hk hag
  by_cases hop : D.IsOp k
  · rw [tval_op D c φ y hW ov hk hop, tval_op D c φ y hW ov' hk hop,
      hag _ Relation.ReflTransGen.refl]
    have hch : ∀ κ : Fin 2, D.nodeVal c φ y ov (D.child k κ) = D.nodeVal c φ y ov' (D.child k κ) := by
      intro κ
      rcases child_cases D k κ with ⟨ho, e⟩ | ⟨ho, e⟩ <;> rw [e]
      · simp only [Dag.nodeVal]
        have hl := slot_lt D hW hk hop κ
        refine ih _ hl (by omega) (fun w hw => hag w ?_)
        exact hw.tail (e ▸ childOf_child D hk hop κ)
      · simp only [Dag.nodeVal]
        rw [hag _ (Relation.ReflTransGen.single (e ▸ childOf_child D hk hop κ))]
    rw [hch 0, hch 1]
  · rw [tval_nonop D c φ y ov hop, tval_nonop D c φ y ov' hop, hag _ Relation.ReflTransGen.refl]


lemma nodeVal_agree (hW : D.WellFormed) (ov ov' : Node → Option ℝ) {k : ℕ} (hk : k < D.size)
    (hop : D.IsOp k) (j : Fin 2) (hag : ∀ w, D.Below w (D.child k j) → ov w = ov' w) :
    D.nodeVal c φ y ov (D.child k j) = D.nodeVal c φ y ov' (D.child k j) := by
  rcases child_cases D k j with ⟨ho, e⟩ | ⟨ho, e⟩ <;> rw [e] at hag ⊢
  · simp only [Dag.nodeVal]
    exact tval_agree D c φ y hW ov ov' _ (by have := slot_lt D hW hk hop j; omega) hag
  · simp only [Dag.nodeVal]
    rw [hag _ Relation.ReflTransGen.refl]

lemma feeds_childOf {a b : ℕ} (hf : D.Feeds a b) (hopa : D.IsOp a) :
    D.ChildOf (.gate a) (.gate b) := by
  obtain ⟨hb, hopb, κ, hs⟩ := hf
  rcases child_cases D b κ with ⟨_, e⟩ | ⟨ho, _⟩
  · rw [hs] at e; rw [← e]; exact childOf_child D hb hopb κ
  · exact absurd (hs ▸ hopa) ho

lemma gate_below_out (hF : D.IsScalarFormula) {k : ℕ} (hk : k < D.size) (hop : D.IsOp k) :
    D.Below (.gate k) (.gate D.out) := by
  have key : ∀ b, Relation.ReflTransGen D.Feeds k b →
      b < D.size ∧ D.IsOp b ∧ D.Below (.gate k) (.gate b) := by
    intro b h
    induction h with
    | refl => exact ⟨hk, hop, Relation.ReflTransGen.refl⟩
    | tail _ hf ih =>
      exact ⟨hf.1, hf.2.1, ih.2.2.tail (feeds_childOf D hf ih.2.1)⟩
  exact (key _ (hF.2.2.1 k hk)).2.2

noncomputable def hfun (v : ℕ) (κ : Fin 2) (t : ℝ) : ℝ :=
  φ v (if κ = 0 then (t, (D.childArgs c φ y v).2) else ((D.childArgs c φ y v).1, t))

lemma comp (hF : D.IsScalarFormula) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    D.Fnode c φ y (D.child v κ) = fun t => D.Fnode c φ y (.gate v) (hfun D c φ y v κ t) := by
  funext t
  unfold Dag.Fnode
  have hW := hF.1
  have rc : rank (D.child v κ) < rank (.gate v) := childOf_rank D hW (childOf_child D hv hop κ)
  have claim : ∀ k, k < D.size → D.Below (.gate v) (.gate k) →
      D.tval c φ y (fun w => if w = (D.child v κ) then some t else none) k =
        D.tval c φ y (fun w => if w = .gate v then some (hfun D c φ y v κ t) else none) k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih hk hb
    have hrk := below_rank D hW hb
    have hk1 : (Node.gate k) ≠ (D.child v κ) := by intro h; rw [← h] at rc; simp [rank] at rc hrk; omega
    by_cases hkv : k = v
    · subst hkv
      rw [tval_op D c φ y hW _ hk hop, tval_op D c φ y hW _ hk hop]
      simp only [if_neg hk1, if_pos rfl, Option.getD_some, Option.getD_none]
      have h1 : D.nodeVal c φ y (fun w => if w = (D.child k κ) then some t else none) (D.child k κ) = t :=
        nodeVal_of_some D c φ y _ _ t (by simp)
      have h2 : ∀ j : Fin 2, j ≠ κ →
          D.nodeVal c φ y (fun w => if w = (D.child k κ) then some t else none) (D.child k j) =
            D.nodeVal c φ y Dag.noOv (D.child k j) := by
        intro j hj
        refine nodeVal_agree D c φ y hW _ _ hk hop j (fun w hw => ?_)
        have : w ≠ (D.child k κ) := by
          rintro rfl
          exact siblings D hF hk hop hj hw Relation.ReflTransGen.refl
        simp [this, Dag.noOv]
      simp only [if_true, Option.getD_some]
      unfold hfun Dag.childArgs
      fin_cases κ
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at h1 h2 ⊢
        rw [h1, h2 1 (by decide)]
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at h1 h2 ⊢
        rw [h1, h2 0 (by decide)]
    · rcases Relation.ReflTransGen.cases_tail hb with heq | ⟨z, hz, hzk⟩
      · exact absurd (Node.gate.inj heq) hkv
      obtain ⟨k', j0, hk', hkk, hopk, rfl⟩ := hzk
      cases hk'
      rw [tval_op D c φ y hW _ hk hopk, tval_op D c φ y hW _ hk hopk]
      have hk2 : (Node.gate k) ≠ Node.gate v := fun h => hkv (Node.gate.inj h)
      simp only [if_neg hk1, if_neg hk2, Option.getD_none]
      have hch : ∀ j : Fin 2,
          D.nodeVal c φ y (fun w => if w = (D.child v κ) then some t else none) (D.child k j) =
          D.nodeVal c φ y (fun w => if w = .gate v then some (hfun D c φ y v κ t) else none)
            (D.child k j) := by
        intro j
        by_cases hj : j = j0
        · subst hj
          rcases child_cases D k j with ⟨ho, e⟩ | ⟨ho, e⟩
          · rw [e] at hz ⊢
            simp only [Dag.nodeVal]
            have hl := slot_lt D hW hk hopk j
            exact ih _ hl (by omega) hz
          · rw [e] at hz; have := (below_leaf D).1 hz; cases this
        · refine nodeVal_agree D c φ y hW _ _ hk hopk j (fun w hw => ?_)
          have hwc : w ≠ (D.child v κ) := by
            rintro rfl
            exact siblings D hF hk hopk hj hw
              ((Relation.ReflTransGen.single (childOf_child D hv hop κ)).trans hz)
          have hwv : w ≠ .gate v := by
            rintro rfl
            exact siblings D hF hk hopk hj hw hz
          simp [hwc, hwv]
      rw [hch 0, hch 1]
  exact claim _ hF.1.1 (gate_below_out D hF hv hop)


lemma cd2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  have h := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)
  exact ⟨h.1, h.2.2.differentiable (by norm_num)⟩

lemma hfun_contDiff (hφ : D.LocalC2 φ) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    ContDiff ℝ 2 (hfun D c φ y v κ) := by
  unfold hfun
  have := hφ v hv hop
  fin_cases κ
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    exact this.comp (contDiff_id.prodMk contDiff_const)
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact this.comp (contDiff_const.prodMk contDiff_id)

lemma Fnode_out : D.Fnode c φ y (.gate D.out) = id := by
  funext t; simp only [Dag.Fnode]; rw [Dag.tval]; simp

lemma Fgate_contDiff (hF : D.IsScalarFormula) (hφ : D.LocalC2 φ) :
    ∀ m k, D.size - k ≤ m → k < D.size → D.IsOp k → ContDiff ℝ 2 (D.Fnode c φ y (.gate k)) := by
  intro m
  induction m with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    intro k h1 hk hop
    rcases Relation.ReflTransGen.cases_head (hF.2.2.1 k hk) with h | ⟨j, hf, -⟩
    · rw [h, Fnode_out]; exact contDiff_id
    · obtain ⟨hj, hopj, κ, hs⟩ := hf
      have hlt := slot_lt D hF.1 hj hopj κ
      rw [hs] at hlt
      have hc : D.child j κ = .gate k := by
        rcases child_cases D j κ with ⟨_, e⟩ | ⟨ho, _⟩
        · rw [e, hs]
        · exact absurd (hs ▸ hop) ho
      rw [← hc, comp D c φ y hF hj hopj κ]
      exact (ih j (by omega) hj hopj).comp (hfun_contDiff D c φ y hφ hj hopj κ)

lemma hfun_at (hW : D.WellFormed) {v : ℕ} (hv : v < D.size) (hop : D.IsOp v) (κ : Fin 2) :
    hfun D c φ y v κ (D.nodeVal c φ y Dag.noOv (D.child v κ)) =
      D.nodeVal c φ y Dag.noOv (.gate v) := by
  simp only [Dag.nodeVal]
  rw [tval_op D c φ y hW _ hv hop]
  unfold hfun Dag.childArgs
  fin_cases κ <;> simp [Dag.noOv, Dag.nodeVal]

lemma hfun_deriv {v : ℕ} (κ : Fin 2) :
    deriv (hfun D c φ y v κ) (D.nodeVal c φ y Dag.noOv (D.child v κ)) =
      lp1 (φ v) κ (D.childArgs c φ y v) := by
  unfold hfun lp1
  fin_cases κ <;> simp [Dag.childArgs]

lemma hfun_deriv2 {v : ℕ} (κ : Fin 2) :
    deriv (deriv (hfun D c φ y v κ)) (D.nodeVal c φ y Dag.noOv (D.child v κ)) =
      lp2 (φ v) κ (D.childArgs c φ y v) := by
  unfold hfun lp2 lp1
  fin_cases κ <;> simp [Dag.childArgs]

theorem eq2 (hD : D.IsScalarFormula) (hout : D.IsOp D.out)
    (hφ : D.LocalC2 φ) :
    (∀ u ∈ D.nodes, ContDiff ℝ 2 (D.Fnode c φ y u)) ∧
      D.adjA c φ y (.gate D.out) = 1 ∧ D.adjB c φ y (.gate D.out) = 0 ∧
      ∀ v < D.size, D.IsOp v → ∀ κ : Fin 2,
        D.adjA c φ y (D.child v κ) =
            D.adjA c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ∧
        D.adjB c φ y (D.child v κ) =
            D.adjB c φ y (.gate v) * lp1 (φ v) κ (D.childArgs c φ y v) ^ 2 +
              D.adjA c φ y (.gate v) * lp2 (φ v) κ (D.childArgs c φ y v) := by
  have hG : ∀ k, k < D.size → D.IsOp k → ContDiff ℝ 2 (D.Fnode c φ y (.gate k)) :=
    fun k hk hop => Fgate_contDiff D c φ y hD hφ (D.size - k) k le_rfl hk hop
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    unfold Dag.nodes at hu
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_product, Finset.mem_univ, and_true] at hu
    rcases hu with ⟨k, ⟨hk, hop⟩, rfl⟩ | ⟨ℓ, ⟨hk, hop, hno⟩, rfl⟩
    · exact hG k hk hop
    · have hc : D.child ℓ.1 ℓ.2 = .leaf ℓ := by
        rcases child_cases D ℓ.1 ℓ.2 with ⟨ho, _⟩ | ⟨_, e⟩
        · exact absurd ho hno
        · rw [e]
      rw [← hc, comp D c φ y hD hk hop]
      exact (hG _ hk hop).comp (hfun_contDiff D c φ y hφ hk hop _)
  · simp [Dag.adjA, Fnode_out]
  · simp only [Dag.adjB, Fnode_out]
    have : deriv (id : ℝ → ℝ) = fun _ => 1 := by funext t; simp
    rw [this]; simp
  · intro v hv hop κ
    have hFv := cd2 (hG v hv hop)
    have hh := cd2 (hfun_contDiff D c φ y hφ hv hop κ)
    set F := D.Fnode c φ y (.gate v) with hFdef
    set h := hfun D c φ y v κ with hhdef
    set a := D.nodeVal c φ y Dag.noOv (D.child v κ) with ha
    have hcomp : D.Fnode c φ y (D.child v κ) = fun t => F (h t) := comp D c φ y hD hv hop κ
    have hha : h a = D.nodeVal c φ y Dag.noOv (.gate v) := hfun_at D c φ y hD.1 hv hop κ
    have hd1 : deriv h a = lp1 (φ v) κ (D.childArgs c φ y v) := hfun_deriv D c φ y κ
    have hd2 : deriv (deriv h) a = lp2 (φ v) κ (D.childArgs c φ y v) := hfun_deriv2 D c φ y κ
    have hder : deriv (fun t => F (h t)) = fun t => deriv F (h t) * deriv h t := by
      funext t
      exact ((hFv.1 (h t)).hasDerivAt.comp t (hh.1 t).hasDerivAt).deriv
    constructor
    · show deriv (D.Fnode c φ y (D.child v κ)) a = deriv F (D.nodeVal c φ y Dag.noOv (.gate v)) * _
      rw [hcomp, hder]; simp only; rw [hha, hd1]
    · show deriv (deriv (D.Fnode c φ y (D.child v κ))) a =
        deriv (deriv F) (D.nodeVal c φ y Dag.noOv (.gate v)) * _ ^ 2 +
          deriv F (D.nodeVal c φ y Dag.noOv (.gate v)) * _
      rw [hcomp, hder]
      have H : HasDerivAt (fun t => deriv F (h t) * deriv h t)
          (deriv (deriv F) (h a) * deriv h a * deriv h a + deriv F (h a) * deriv (deriv h) a) a :=
        (((hFv.2 (h a)).hasDerivAt.comp a (hh.1 a).hasDerivAt).mul (hh.2 a).hasDerivAt)
      rw [H.deriv, hha, hd1, hd2]
      ring

end P2M43

namespace P2M43

variable {n : ℕ} (D : Dag n) (c : ℕ → ℝ) (φ : ℕ → ℝ × ℝ → ℝ) (y : ℕ × Fin 2 → ℝ)

/-! ## Facts about C² functions of two variables -/

lemma phi_d1 {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z2 : ℝ) : Differentiable ℝ (fun r => ψ (r, z2)) :=
  ((hψ.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const _)))

lemma phi_d2 {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z1 : ℝ) : Differentiable ℝ (fun r => ψ (z1, r)) :=
  ((hψ.differentiable (by norm_num)).comp ((differentiable_const _).prodMk differentiable_id))

lemma lp1_eq_fderiv {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z1 t : ℝ) :
    lp1 ψ 0 (z1, t) = fderiv ℝ ψ (z1, t) (1, 0) := by
  have hd : DifferentiableAt ℝ ψ (z1, t) := (hψ.differentiable (by norm_num)) _
  have h2 : HasDerivAt (fun r : ℝ => (r, t)) ((1 : ℝ), (0 : ℝ)) z1 :=
    (hasDerivAt_id z1).prodMk (hasDerivAt_const z1 t)
  have h3 := hd.hasFDerivAt.comp_hasDerivAt z1 h2
  simp only [lp1, if_pos rfl]
  exact h3.deriv

lemma lp1_d {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (z1 : ℝ) :
    Differentiable ℝ (fun t => lp1 ψ 0 (z1, t)) := by
  have e : (fun t => lp1 ψ 0 (z1, t)) = fun t => fderiv ℝ ψ (z1, t) (1, 0) := by
    funext t; exact lp1_eq_fderiv hψ z1 t
  rw [e]
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fun t : ℝ => fderiv ℝ ψ (z1, t)) :=
    h1.comp (contDiff_const.prodMk contDiff_id)
  exact (h2.clm_apply contDiff_const).differentiable (by norm_num)

/-! ## Changing leaf values and overrides -/

lemma tval_lv (y1 y2 : ℕ × Fin 2 → ℝ) (ov1 ov2 : Node → Option ℝ)
    (hg : ∀ k, ov1 (.gate k) = ov2 (.gate k))
    (hl : ∀ ℓ, (ov1 (.leaf ℓ)).getD (D.leafVal c y1 ℓ) = (ov2 (.leaf ℓ)).getD (D.leafVal c y2 ℓ)) :
    ∀ k, D.tval c φ y1 ov1 k = D.tval c φ y2 ov2 k := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih
  rw [Dag.tval, Dag.tval, hg]
  congr 1
  cases D.gate k with
  | input i => rfl
  | const => rfl
  | op p q =>
    by_cases h1 : p < k ∧ q < k
    · simp only [dif_pos h1, ih p h1.1, ih q h1.2, hl]
    · simp only [dif_neg h1]

lemma nodeVal_lv (y1 y2 : ℕ × Fin 2 → ℝ) (ov1 ov2 : Node → Option ℝ)
    (hg : ∀ k, ov1 (.gate k) = ov2 (.gate k))
    (hl : ∀ ℓ, (ov1 (.leaf ℓ)).getD (D.leafVal c y1 ℓ) = (ov2 (.leaf ℓ)).getD (D.leafVal c y2 ℓ))
    (x : Node) : D.nodeVal c φ y1 ov1 x = D.nodeVal c φ y2 ov2 x := by
  cases x with
  | gate k => exact tval_lv D c φ y1 y2 ov1 ov2 hg hl k
  | leaf ℓ => exact hl ℓ

def IsInLeaf (ℓ : ℕ × Fin 2) : Prop := ∃ i, D.gate (D.slot ℓ.1 ℓ.2) = .input i

lemma inleaf_of_mem {i : Fin n} {ℓ : ℕ × Fin 2} (h : ℓ ∈ D.leavesOf i) : IsInLeaf D ℓ := by
  unfold Dag.leavesOf at h
  simp only [Finset.mem_filter] at h
  exact ⟨i, h.2.2⟩

lemma leafVal_self {ℓ : ℕ × Fin 2} (h : IsInLeaf D ℓ) : D.leafVal c y ℓ = y ℓ := by
  obtain ⟨i, hi⟩ := h
  unfold Dag.leafVal; rw [hi]

lemma leafVal_upd {ℓ ℓ' : ℕ × Fin 2} (t : ℝ) (h : IsInLeaf D ℓ) :
    D.leafVal c (Function.update y ℓ t) ℓ' = if ℓ' = ℓ then t else D.leafVal c y ℓ' := by
  split_ifs with he
  · subst he; rw [leafVal_self D c _ h]; simp
  · unfold Dag.leafVal
    cases D.gate (D.slot ℓ'.1 ℓ'.2) with
    | input _ => simp [Function.update_of_ne he]
    | const => rfl
    | op _ _ => rfl

/-- Overriding a leaf. -/
def ovL (ℓ : ℕ × Fin 2) (t : ℝ) (ov : Node → Option ℝ) : Node → Option ℝ :=
  fun w => if w = .leaf ℓ then some t else ov w

lemma upd_ov {ℓ : ℕ × Fin 2} (hℓ : IsInLeaf D ℓ) (t : ℝ) (ov : Node → Option ℝ)
    (hn : ov (.leaf ℓ) = none) (x : Node) :
    D.nodeVal c φ (Function.update y ℓ t) ov x = D.nodeVal c φ y (ovL ℓ t ov) x := by
  apply nodeVal_lv
  · intro k; simp [ovL]
  · intro ℓ'
    rw [leafVal_upd D c y t hℓ]
    by_cases he : ℓ' = ℓ
    · subst he; simp [ovL, hn]
    · have : (Node.leaf ℓ' = Node.leaf ℓ) ↔ False := by simp [he]
      simp [ovL, he]

lemma ovL_self {ℓ : ℕ × Fin 2} (hℓ : IsInLeaf D ℓ) (ov : Node → Option ℝ)
    (hn : ov (.leaf ℓ) = none) (x : Node) :
    D.nodeVal c φ y (ovL ℓ (y ℓ) ov) x = D.nodeVal c φ y ov x := by
  apply nodeVal_lv
  · intro k; simp [ovL]
  · intro ℓ'
    by_cases he : ℓ' = ℓ
    · subst he; simp [ovL, hn, leafVal_self D c y hℓ]
    · simp [ovL, he]

/-- Overriding a gate by its own value changes nothing. -/
lemma override_self (ov : Node → Option ℝ) (k0 : ℕ) (τ : ℝ) (hτ : D.tval c φ y ov k0 = τ) :
    ∀ k, D.tval c φ y (fun w => if w = .gate k0 then some τ else ov w) k =
      D.tval c φ y ov k := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih
  by_cases hk : k = k0
  · subst hk
    rw [← hτ]
    conv_lhs => rw [Dag.tval]
    simp
  · rw [Dag.tval, Dag.tval]
    simp only [Node.gate.injEq, hk, if_false]
    congr 1
    cases D.gate k with
    | input i => rfl
    | const => rfl
    | op p q =>
      by_cases h1 : p < k ∧ q < k
      · simp only [dif_pos h1, ih p h1.1, ih q h1.2, reduceCtorEq, if_false]
      · simp only [dif_neg h1]

/-- Overrides strictly inside the subtree of an overridden gate are irrelevant. -/
lemma tval_hide (hF : D.IsScalarFormula) (w : ℕ) (ov1 ov2 : Node → Option ℝ)
    (τ : ℝ) (hw : ov1 (.gate w) = some τ) (hw2 : ov2 (.gate w) = some τ)
    (hag : ∀ x, ¬ D.Below x (.gate w) → ov1 x = ov2 x) :
    ∀ k, k < D.size → ¬ (D.Below (.gate k) (.gate w) ∧ k ≠ w) →
      D.tval c φ y ov1 k = D.tval c φ y ov2 k := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih hk hnb
  by_cases hkw : k = w
  · subst hkw; rw [Dag.tval, Dag.tval, hw, hw2]; rfl
  · have hnb' : ¬ D.Below (.gate k) (.gate w) := fun h => hnb ⟨h, hkw⟩
    have hgk : ov1 (.gate k) = ov2 (.gate k) := hag _ hnb'
    by_cases hop : D.IsOp k
    · rw [tval_op D c φ y hF.1 _ hk hop, tval_op D c φ y hF.1 _ hk hop, hgk]
      have hch : ∀ j : Fin 2, D.nodeVal c φ y ov1 (D.child k j) =
          D.nodeVal c φ y ov2 (D.child k j) := by
        intro j
        have hcw : ¬ (D.Below (D.child k j) (.gate w) ∧ D.child k j ≠ .gate w) := by
          rintro ⟨hb, hne⟩
          rcases Relation.ReflTransGen.cases_head hb with he | ⟨z, hz1, hz2⟩
          · exact hne he
          · have := parent_unique D hF hz1 (childOf_child D hk hop j)
            subst this
            exact hnb' hz2
        rcases child_cases D k j with ⟨ho, e⟩ | ⟨ho, e⟩ <;> rw [e] at hcw ⊢
        · simp only [Dag.nodeVal]
          have hl := slot_lt D hF.1 hk hop j
          refine ih _ hl (by omega) ?_
          rintro ⟨hb, hne⟩
          exact hcw ⟨hb, fun h => hne (Node.gate.inj h)⟩
        · simp only [Dag.nodeVal]
          rw [hag]
          intro hb
          exact hcw ⟨hb, by simp⟩
      rw [hch 0, hch 1]
    · rw [tval_nonop D c φ y _ hop, tval_nonop D c φ y _ hop, hgk]


lemma hasDeriv_gate (hD : D.IsScalarFormula) (hφ : D.LocalC2 φ) {ℓ : ℕ × Fin 2}
    (hℓ : IsInLeaf D ℓ) :
    ∀ w, w < D.size → D.IsOp w → D.Below (.leaf ℓ) (.gate w) →
      HasDerivAt (fun t => D.tval c φ y (ovL ℓ t Dag.noOv) w) (D.dGate c φ y (.leaf ℓ) w) (y ℓ) := by
  intro w
  refine Nat.strong_induction_on w ?_
  intro w ih hw hop hb
  have hW := hD.1
  rcases Relation.ReflTransGen.cases_tail hb with heq | ⟨z, hz, hzw⟩
  · cases heq
  obtain ⟨w', j0, hw', -, -, rfl⟩ := hzw
  cases hw'
  have hother : ∀ j, j ≠ j0 → ∀ t, D.nodeVal c φ y (ovL ℓ t Dag.noOv) (D.child w j) =
      D.nodeVal c φ y Dag.noOv (D.child w j) := by
    intro j hj t
    refine nodeVal_agree D c φ y hW _ _ hw hop j (fun x hx => ?_)
    have : x ≠ .leaf ℓ := by rintro rfl; exact siblings D hD hw hop hj hx hz
    simp [ovL, this]
  have hself : D.nodeVal c φ y (ovL ℓ (y ℓ) Dag.noOv) (D.child w j0) =
      D.nodeVal c φ y Dag.noOv (D.child w j0) := ovL_self D c φ y hℓ _ rfl _
  have hd0 : HasDerivAt (fun t => D.nodeVal c φ y (ovL ℓ t Dag.noOv) (D.child w j0))
      (if D.IsOp (D.slot w j0) then D.dGate c φ y (.leaf ℓ) (D.slot w j0) else 1) (y ℓ) := by
    rcases child_cases D w j0 with ⟨ho, e⟩ | ⟨ho, e⟩
    · rw [if_pos ho]; rw [e] at hz ⊢
      simp only [Dag.nodeVal]
      have hl := slot_lt D hW hw hop j0
      exact ih _ hl (by omega) ho hz
    · rw [if_neg ho]; rw [e] at hz ⊢
      have h1 := (below_leaf D).1 hz
      have h2 : ℓ = (w, j0) := Node.leaf.inj h1
      have : (fun t => D.nodeVal c φ y (ovL ℓ t Dag.noOv) (.leaf (w, j0))) = fun t => t := by
        funext t; simp [Dag.nodeVal, ovL, h2]
      rw [this]; exact hasDerivAt_id' _
  have hval : ∀ t, D.tval c φ y (ovL ℓ t Dag.noOv) w =
      φ w (D.nodeVal c φ y (ovL ℓ t Dag.noOv) (D.child w 0),
        D.nodeVal c φ y (ovL ℓ t Dag.noOv) (D.child w 1)) := by
    intro t; rw [tval_op D c φ y hW _ hw hop]; simp [ovL, Dag.noOv]
  obtain ⟨p, q, hg⟩ := hop
  have hpq := hW.2 w hw p q hg
  have hdg : D.dGate c φ y (.leaf ℓ) w =
      if D.Below (.leaf ℓ) (D.child w 0) then
        lp1 (φ w) 0 (D.childArgs c φ y w) * (if D.IsOp p then D.dGate c φ y (.leaf ℓ) p else 1)
      else if D.Below (.leaf ℓ) (D.child w 1) then
        lp1 (φ w) 1 (D.childArgs c φ y w) * (if D.IsOp q then D.dGate c φ y (.leaf ℓ) q else 1)
      else 0 := by
    conv_lhs => rw [Dag.dGate]
    simp only [reduceCtorEq, if_false, hg]
    rw [dif_pos hpq]
  have hφw := hφ w hw ⟨p, q, hg⟩
  rw [hdg]
  fin_cases j0
  · simp only [Fin.zero_eta, Fin.isValue] at hd0 hself hother ⊢
    rw [if_pos (show D.Below (.leaf ℓ) (D.child w 0) from hz)]
    rw [slot0 D hg] at hd0
    have hK := hother 1 (by decide)
    have hfe : (fun t => D.tval c φ y (ovL ℓ t Dag.noOv) w) = fun t =>
        φ w (D.nodeVal c φ y (ovL ℓ t Dag.noOv) (D.child w 0),
          D.nodeVal c φ y Dag.noOv (D.child w 1)) := by
      funext t; rw [hval, hK]
    rw [hfe]
    have hφd : HasDerivAt (fun r => φ w (r, D.nodeVal c φ y Dag.noOv (D.child w 1)))
        (lp1 (φ w) 0 (D.childArgs c φ y w))
        (D.nodeVal c φ y (ovL ℓ (y ℓ) Dag.noOv) (D.child w 0)) := by
      rw [hself]
      have := (phi_d1 hφw (D.nodeVal c φ y Dag.noOv (D.child w 1)) (D.nodeVal c φ y Dag.noOv (D.child w 0))).hasDerivAt
      simpa [lp1, Dag.childArgs] using this
    exact hφd.comp (y ℓ) hd0
  · simp only [Fin.mk_one, Fin.isValue] at hd0 hself hother ⊢
    have hn0 : ¬ D.Below (.leaf ℓ) (D.child w 0) := fun h =>
      siblings D hD hw ⟨p, q, hg⟩ (by decide : (0 : Fin 2) ≠ 1) h hz
    rw [if_neg hn0, if_pos (show D.Below (.leaf ℓ) (D.child w 1) from hz)]
    rw [slot1 D hg] at hd0
    have hK := hother 0 (by decide)
    have hfe : (fun t => D.tval c φ y (ovL ℓ t Dag.noOv) w) = fun t =>
        φ w (D.nodeVal c φ y Dag.noOv (D.child w 0),
          D.nodeVal c φ y (ovL ℓ t Dag.noOv) (D.child w 1)) := by
      funext t; rw [hval, hK]
    rw [hfe]
    have hφd : HasDerivAt (fun r => φ w (D.nodeVal c φ y Dag.noOv (D.child w 0), r))
        (lp1 (φ w) 1 (D.childArgs c φ y w))
        (D.nodeVal c φ y (ovL ℓ (y ℓ) Dag.noOv) (D.child w 1)) := by
      rw [hself]
      have := (phi_d2 hφw (D.nodeVal c φ y Dag.noOv (D.child w 0)) (D.nodeVal c φ y Dag.noOv (D.child w 1))).hasDerivAt
      simpa [lp1, Dag.childArgs] using this
    exact hφd.comp (y ℓ) hd0

lemma hasDeriv_any (hD : D.IsScalarFormula) (hφ : D.LocalC2 φ) {ℓ : ℕ × Fin 2}
    (hℓ : IsInLeaf D ℓ) (x : Node) (hx : ∀ k, x = .gate k → k < D.size ∧ D.IsOp k)
    (hb : D.Below (.leaf ℓ) x) :
    HasDerivAt (fun t => D.nodeVal c φ y (ovL ℓ t Dag.noOv) x) (D.dpath c φ y x (.leaf ℓ)) (y ℓ) := by
  cases x with
  | gate k =>
    obtain ⟨hk, hop⟩ := hx k rfl
    exact hasDeriv_gate D c φ y hD hφ hℓ k hk hop hb
  | leaf ℓ' =>
    have h2 : ℓ = ℓ' := Node.leaf.inj ((below_leaf D).1 hb)
    subst h2
    have : (fun t => D.nodeVal c φ y (ovL ℓ t Dag.noOv) (.leaf ℓ)) = fun t => t := by
      funext t; simp [Dag.nodeVal, ovL]
    rw [this]; simp only [Dag.dpath, if_true]; exact hasDerivAt_id' _

lemma child_ok (hW : D.WellFormed) {w : ℕ} (hw : w < D.size) (hop : D.IsOp w) (j : Fin 2) :
    ∀ k, D.child w j = .gate k → k < D.size ∧ D.IsOp k := by
  intro k hk
  rcases child_cases D w j with ⟨ho, e⟩ | ⟨ho, e⟩ <;> rw [e] at hk
  · cases hk; exact ⟨by have := slot_lt D hW hw hop j; omega, ho⟩
  · cases hk

theorem eq3 (hD : D.IsScalarFormula) (hφ : D.LocalC2 φ) :
    (∀ (i : Fin n), ∀ ℓ ∈ D.leavesOf i, ∀ u ∈ D.nodes, D.Below (.leaf ℓ) u →
        pd (fun y' => D.nodeVal c φ y' Dag.noOv u) ℓ y = D.dpath c φ y u (.leaf ℓ)) ∧
      (∀ (i : Fin n), ∀ ℓ ∈ D.leavesOf i,
        pd (pd (D.gfun c φ) ℓ) ℓ y = D.adjB c φ y (.leaf ℓ)) ∧
      ∀ (i i' : Fin n), ∀ ℓ ∈ D.leavesOf i, ∀ ℓ' ∈ D.leavesOf i', ∀ w < D.size, D.IsOp w →
        D.Below (.leaf ℓ) (D.child w 0) → D.Below (.leaf ℓ') (D.child w 1) →
          pd (pd (D.gfun c φ) ℓ) ℓ' y =
            D.Kfac c φ y w * D.dpath c φ y (D.child w 0) (.leaf ℓ) *
              D.dpath c φ y (D.child w 1) (.leaf ℓ') := by
  have hW := hD.1
  refine ⟨?_, ?_, ?_⟩
  · intro i ℓ hℓ u hu hb
    have hl := inleaf_of_mem D hℓ
    unfold pd
    have e : (fun t => D.nodeVal c φ (Function.update y ℓ t) Dag.noOv u) =
        fun t => D.nodeVal c φ y (ovL ℓ t Dag.noOv) u := by
      funext t; exact upd_ov D c φ y hl t _ rfl u
    rw [e]
    refine (hasDeriv_any D c φ y hD hφ hl u ?_ hb).deriv
    intro k hk; subst hk
    unfold Dag.nodes at hu
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Finset.mem_product, Finset.mem_univ, and_true] at hu
    rcases hu with ⟨k', ⟨hk, hop⟩, he⟩ | ⟨ℓ, _, he⟩
    · cases he; exact ⟨hk, hop⟩
    · cases he
  · intro i ℓ hℓ
    have hl := inleaf_of_mem D hℓ
    have hF : ∀ y0 : ℕ × Fin 2 → ℝ, ∀ t, D.gfun c φ (Function.update y0 ℓ t) =
        D.Fnode c φ y0 (.leaf ℓ) t := by
      intro y0 t
      have := upd_ov D c φ y0 hl t Dag.noOv rfl (.gate D.out)
      simp only [Dag.nodeVal] at this
      simp only [Dag.gfun, Dag.Fnode, this]
      rfl
    have e1 : (fun u => pd (D.gfun c φ) ℓ (Function.update y ℓ u)) =
        deriv (D.Fnode c φ y (.leaf ℓ)) := by
      funext u
      unfold pd
      simp only [Function.update_idem, Function.update_self, hF]
    unfold pd at e1 ⊢
    rw [e1]
    simp only [Dag.adjB, Dag.nodeVal, Dag.noOv, Option.getD_none, leafVal_self D c y hl]
  · intro i i' ℓ hℓ ℓ' hℓ' w hw hop hb0 hb1
    have hl := inleaf_of_mem D hℓ
    have hl' := inleaf_of_mem D hℓ'
    have hne : ℓ ≠ ℓ' := by
      rintro rfl; exact siblings D hD hw hop (by decide : (0 : Fin 2) ≠ 1) hb0 hb1
    have hφw := hφ w hw hop
    set A := fun t => D.nodeVal c φ y (ovL ℓ t Dag.noOv) (D.child w 0) with hAdef
    set B := fun s => D.nodeVal c φ y (ovL ℓ' s Dag.noOv) (D.child w 1) with hBdef
    set F := D.Fnode c φ y (.gate w) with hFdef
    have hbw0 : D.Below (.leaf ℓ) (.gate w) := hb0.tail (childOf_child D hw hop 0)
    have hbw1 : D.Below (.leaf ℓ') (.gate w) := hb1.tail (childOf_child D hw hop 1)
    have key : ∀ t s, D.gfun c φ (Function.update (Function.update y ℓ' s) ℓ t) =
        F (φ w (A t, B s)) := by
      intro t s
      have e1 := upd_ov D c φ (Function.update y ℓ' s) hl t Dag.noOv rfl (.gate D.out)
      have e2 := upd_ov D c φ y hl' s (ovL ℓ t Dag.noOv)
        (by simp [ovL, Ne.symm hne, Dag.noOv]) (.gate D.out)
      simp only [Dag.nodeVal] at e1 e2
      set ov2 := ovL ℓ' s (ovL ℓ t Dag.noOv) with hov2
      have hτ : D.tval c φ y ov2 w = φ w (A t, B s) := by
        rw [tval_op D c φ y hW _ hw hop]
        have h0 : ov2 (.gate w) = none := by simp [hov2, ovL, Dag.noOv]
        rw [h0, Option.getD_none]
        congr 2
        · refine nodeVal_agree D c φ y hW _ _ hw hop 0 (fun x hx => ?_)
          have : x ≠ .leaf ℓ' := by
            rintro rfl; exact siblings D hD hw hop (by decide : (0 : Fin 2) ≠ 1) hx hb1
          simp [hov2, ovL, this]
        · refine nodeVal_agree D c φ y hW _ _ hw hop 1 (fun x hx => ?_)
          have : x ≠ .leaf ℓ := by
            rintro rfl; exact siblings D hD hw hop (by decide : (0 : Fin 2) ≠ 1) hb0 hx
          simp [hov2, ovL, this]
      have e3 := override_self D c φ y ov2 w _ hτ D.out
      have e4 := tval_hide D c φ y hD w
        (fun x => if x = .gate w then some (φ w (A t, B s)) else ov2 x)
        (fun x => if x = .gate w then some (φ w (A t, B s)) else none) (φ w (A t, B s))
        (by simp) (by simp) (by
          intro x hx
          have h1 : x ≠ .gate w := by rintro rfl; exact hx Relation.ReflTransGen.refl
          have h2 : x ≠ .leaf ℓ := by rintro rfl; exact hx hbw0
          have h3 : x ≠ .leaf ℓ' := by rintro rfl; exact hx hbw1
          simp [h1, hov2, ovL, h2, h3, Dag.noOv])
        D.out hD.1.1 (by
          rintro ⟨h1, h2⟩
          have h3 := gate_below_out D hD hw hop
          have r1 := below_rank D hW h1
          have r2 := below_rank D hW h3
          simp [rank] at r1 r2; omega)
      simp only [Dag.gfun, e1, e2, ← e3, e4, hFdef, Dag.Fnode]
    have hA := hasDeriv_any D c φ y hD hφ hl (D.child w 0) (child_ok D hW hw hop 0) hb0
    have hB := hasDeriv_any D c φ y hD hφ hl' (D.child w 1) (child_ok D hW hw hop 1) hb1
    have hA0 : A (y ℓ) = (D.childArgs c φ y w).1 := ovL_self D c φ y hl _ rfl _
    have hB0 : B (y ℓ') = (D.childArgs c φ y w).2 := ovL_self D c φ y hl' _ rfl _
    have hFd := cd2 (Fgate_contDiff D c φ y hD hφ (D.size - w) w le_rfl hw hop)
    set dA := D.dpath c φ y (D.child w 0) (.leaf ℓ)
    set dB := D.dpath c φ y (D.child w 1) (.leaf ℓ')
    have hP : ∀ s, pd (D.gfun c φ) ℓ (Function.update y ℓ' s) =
        deriv F (φ w (A (y ℓ), B s)) * (lp1 (φ w) 0 (A (y ℓ), B s) * dA) := by
      intro s
      unfold pd
      rw [Function.update_of_ne hne]
      have e : (fun t => D.gfun c φ (Function.update (Function.update y ℓ' s) ℓ t)) =
          fun t => F (φ w (A t, B s)) := by funext t; exact key t s
      rw [e]
      have h1 := (hFd.1 (φ w (A (y ℓ), B s))).hasDerivAt
      have h2 := (phi_d1 hφw (B s) (A (y ℓ))).hasDerivAt
      have h3 := h1.comp (y ℓ) (h2.comp (y ℓ) hA)
      rw [show (fun t => F (φ w (A t, B s))) = (F ∘ (fun r => φ w (r, B s)) ∘ A) from rfl, h3.deriv]
      simp [lp1, hFdef]
    show deriv (fun s => pd (D.gfun c φ) ℓ (Function.update y ℓ' s)) (y ℓ') = _
    simp only [hP]
    have h1 := (hFd.2 (φ w (A (y ℓ), B (y ℓ')))).hasDerivAt.comp (y ℓ')
      ((phi_d2 hφw (A (y ℓ)) (B (y ℓ'))).hasDerivAt.comp (y ℓ') hB)
    have h2 := ((lp1_d hφw (A (y ℓ)) (B (y ℓ'))).hasDerivAt.comp (y ℓ') hB).mul_const dA
    have H : HasDerivAt
      (fun s => deriv F (φ w (A (y ℓ), B s)) * (lp1 (φ w) 0 (A (y ℓ), B s) * dA))
      ((deriv (deriv F) (φ w (A (y ℓ), B (y ℓ'))) *
          (deriv (fun r => φ w (A (y ℓ), r)) (B (y ℓ')) * dB)) *
          (lp1 (φ w) 0 (A (y ℓ), B (y ℓ')) * dA) +
        deriv F (φ w (A (y ℓ), B (y ℓ'))) *
          (deriv (fun t => lp1 (φ w) 0 (A (y ℓ), t)) (B (y ℓ')) * dB * dA)) (y ℓ') := h1.mul h2
    rw [H.deriv]
    have hz : (A (y ℓ), B (y ℓ')) = D.childArgs c φ y w := by rw [hA0, hB0]
    have hv : φ w (D.childArgs c φ y w) = D.nodeVal c φ y Dag.noOv (.gate w) := by
      simp only [Dag.nodeVal]; rw [tval_op D c φ y hW _ hw hop]; simp [Dag.noOv, Dag.childArgs]
    rw [hz, hv]
    have l1 : deriv (fun r => φ w ((D.childArgs c φ y w).1, r)) (D.childArgs c φ y w).2 =
        lp1 (φ w) 1 (D.childArgs c φ y w) := by simp [lp1]
    have l2 : deriv (fun r => lp1 (φ w) 0 ((D.childArgs c φ y w).1, r)) (D.childArgs c φ y w).2 =
        lp12 (φ w) (D.childArgs c φ y w) := by simp [lp12]
    rw [hA0, hB0, l1, l2]
    simp only [Dag.Kfac, Dag.adjA, Dag.adjB, hFdef]
    ring

end P2M43

open CancelFreeHessian.Formula in
theorem solution (n : ℕ) (D : Dag n) (hD : D.IsScalarFormula) (hout : D.IsOp D.out)
    (c : ℕ → ℝ) (φ : ℕ → ℝ × ℝ → ℝ) (hφ : D.LocalC2 φ) (y : ℕ × Fin 2 → ℝ) :
    (∀ (i : Fin n), ∀ ℓ ∈ D.leavesOf i, ∀ u ∈ D.nodes, D.Below (.leaf ℓ) u →
        pd (fun y' => D.nodeVal c φ y' Dag.noOv u) ℓ y = D.dpath c φ y u (.leaf ℓ)) ∧
      (∀ (i : Fin n), ∀ ℓ ∈ D.leavesOf i,
        pd (pd (D.gfun c φ) ℓ) ℓ y = D.adjB c φ y (.leaf ℓ)) ∧
      ∀ (i i' : Fin n), ∀ ℓ ∈ D.leavesOf i, ∀ ℓ' ∈ D.leavesOf i', ∀ w < D.size, D.IsOp w →
        D.Below (.leaf ℓ) (D.child w 0) → D.Below (.leaf ℓ') (D.child w 1) →
          pd (pd (D.gfun c φ) ℓ) ℓ' y =
            D.Kfac c φ y w * D.dpath c φ y (D.child w 0) (.leaf ℓ) *
              D.dpath c φ y (D.child w 1) (.leaf ℓ') :=
  P2M43.eq3 D c φ y hD hφ
