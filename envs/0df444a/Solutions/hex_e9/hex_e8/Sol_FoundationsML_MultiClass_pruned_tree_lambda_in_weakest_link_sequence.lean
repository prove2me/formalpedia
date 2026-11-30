-- Prove2me | solution 1 for FoundationsML.MultiClass.pruned_tree_lambda_in_weakest_link_sequence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:06:06.141866+00:00
-- url     : https://prove2.me/submissions/0193ebde-e481-4c6b-bd54-d17376697f2c

import Definitions.hex_57.hex_15.Def_FoundationsML_MultiClass_WeakestLink
import Theorems.hex_91.hex_1e.Thm_FoundationsML_MultiClass_pruned_tree_lambda_unique
import Theorems.hex_70.hex_5d.Thm_FoundationsML_MultiClass_pruned_tree_lambda_nested

open FoundationsML.MultiClass FoundationsML.MultiClass.CostTree

def Opt (lam : ℝ) (T Ts : CostTree) : Prop :=
  IsPruning Ts T ∧
    (∀ T' : CostTree, IsPruning T' T → objective lam Ts ≤ objective lam T') ∧
    (∀ T' : CostTree, IsPruning T' T → objective lam T' = objective lam Ts →
      numLeaves Ts ≤ numLeaves T')

lemma wl_obj_leaf (lam c : ℝ) : objective lam (CostTree.leaf c) = c + lam := by
  simp [objective, leafCost, numLeaves]

lemma wl_obj_node (lam c : ℝ) (l r : CostTree) :
    objective lam (CostTree.node c l r) = objective lam l + objective lam r := by
  simp only [objective, leafCost, numLeaves, Nat.cast_add]; ring

lemma wl_numLeaves_pos : ∀ T : CostTree, 1 ≤ numLeaves T
  | CostTree.leaf _ => by simp [numLeaves]
  | CostTree.node _ l r => by
      have := wl_numLeaves_pos l; simp only [numLeaves]; omega

lemma wl_refl : ∀ T : CostTree, IsPruning T T
  | CostTree.leaf c => IsPruning.leaf c
  | CostTree.node c l r => IsPruning.node c (wl_refl l) (wl_refl r)

lemma wl_trans {A B C : CostTree} (hAB : IsPruning A B) (hBC : IsPruning B C) :
    IsPruning A C := by
  induction hBC generalizing A with
  | leaf c => exact hAB
  | collapse c l r =>
      cases hAB with
      | leaf => exact IsPruning.collapse c l r
  | node c hl hr ihl ihr =>
      cases hAB with
      | collapse => exact IsPruning.collapse c _ _
      | node _ h1 h2 => exact IsPruning.node c (ihl h1) (ihr h2)

lemma wl_numLeaves_le {A B : CostTree} (h : IsPruning A B) : numLeaves A ≤ numLeaves B := by
  induction h with
  | leaf c => exact le_refl _
  | collapse c l r =>
      have := wl_numLeaves_pos l; have := wl_numLeaves_pos r
      simp only [numLeaves]; omega
  | node c hl hr ihl ihr => simp only [numLeaves]; omega

lemma opt_unique {lam : ℝ} {T A B : CostTree} (hA : Opt lam T A) (hB : Opt lam T B) : A = B := by
  obtain ⟨X, _, hX⟩ := pruned_tree_lambda_unique lam T
  exact (hX A hA).trans (hX B hB).symm

lemma opt_restrict {lam : ℝ} {T P A : CostTree} (hA : Opt lam T A) (hP : IsPruning P T)
    (hAP : IsPruning A P) : Opt lam P A :=
  ⟨hAP, fun T' h => hA.2.1 T' (wl_trans h hP), fun T' h he => hA.2.2 T' (wl_trans h hP) he⟩

/-- every internal node has increase `≥ μ` -/
def LinksGe (μ : ℝ) : CostTree → Prop
  | CostTree.leaf _ => True
  | CostTree.node c l r => μ ≤ link c l r ∧ LinksGe μ l ∧ LinksGe μ r

def LinksGt (μ : ℝ) : CostTree → Prop
  | CostTree.leaf _ => True
  | CostTree.node c l r => μ < link c l r ∧ LinksGt μ l ∧ LinksGt μ r

lemma link_ge_iff (μ c : ℝ) (l r : CostTree) :
    μ ≤ link c l r ↔ objective μ (CostTree.node c l r) ≤ objective μ (CostTree.leaf c) := by
  have h1 := wl_numLeaves_pos l; have h2 := wl_numLeaves_pos r
  have hd : (0 : ℝ) < (numLeaves (CostTree.node c l r) : ℝ) - 1 := by
    simp only [numLeaves, Nat.cast_add]
    have : (1 : ℝ) ≤ numLeaves l := by exact_mod_cast h1
    have : (1 : ℝ) ≤ numLeaves r := by exact_mod_cast h2
    linarith
  unfold link
  rw [le_div_iff₀ hd, wl_obj_leaf]
  simp only [objective]
  constructor <;> intro h <;> nlinarith

lemma link_gt_iff (μ c : ℝ) (l r : CostTree) :
    μ < link c l r ↔ objective μ (CostTree.node c l r) < objective μ (CostTree.leaf c) := by
  have h1 := wl_numLeaves_pos l; have h2 := wl_numLeaves_pos r
  have hd : (0 : ℝ) < (numLeaves (CostTree.node c l r) : ℝ) - 1 := by
    simp only [numLeaves, Nat.cast_add]
    have : (1 : ℝ) ≤ numLeaves l := by exact_mod_cast h1
    have : (1 : ℝ) ≤ numLeaves r := by exact_mod_cast h2
    linarith
  unfold link
  rw [lt_div_iff₀ hd, wl_obj_leaf]
  simp only [objective]
  constructor <;> intro h <;> nlinarith

lemma linksGe_of_gt {μ : ℝ} : ∀ {T : CostTree}, LinksGt μ T → LinksGe μ T
  | CostTree.leaf _, _ => trivial
  | CostTree.node _ _ _, ⟨h, hl, hr⟩ => ⟨h.le, linksGe_of_gt hl, linksGe_of_gt hr⟩

lemma linksGe_mono {μ ν : ℝ} (hle : ν ≤ μ) : ∀ {T : CostTree}, LinksGe μ T → LinksGe ν T
  | CostTree.leaf _, _ => trivial
  | CostTree.node _ _ _, ⟨h, hl, hr⟩ => ⟨hle.trans h, linksGe_mono hle hl, linksGe_mono hle hr⟩

lemma linksGt_of_ge_lt {μ ν : ℝ} (hlt : ν < μ) : ∀ {T : CostTree}, LinksGe μ T → LinksGt ν T
  | CostTree.leaf _, _ => trivial
  | CostTree.node _ _ _, ⟨h, hl, hr⟩ =>
      ⟨lt_of_lt_of_le hlt h, linksGt_of_ge_lt hlt hl, linksGt_of_ge_lt hlt hr⟩

/-- (i) if all links are `≥ μ`, the tree itself minimizes `G_μ` among its prunings -/
lemma self_min {μ : ℝ} {T P : CostTree} (hP : IsPruning P T) (hT : LinksGe μ T) :
    objective μ T ≤ objective μ P := by
  induction hP with
  | leaf c => exact le_refl _
  | collapse c l r => exact (link_ge_iff μ c l r).1 hT.1
  | node c hl hr ihl ihr =>
      rw [wl_obj_node, wl_obj_node]; exact add_le_add (ihl hT.2.1) (ihr hT.2.2)

lemma self_strict {μ : ℝ} {T P : CostTree} (hP : IsPruning P T) (hT : LinksGt μ T)
    (he : objective μ P = objective μ T) : P = T := by
  induction hP with
  | leaf c => rfl
  | collapse c l r =>
      have := (link_gt_iff μ c l r).1 hT.1; linarith
  | node c hl hr ihl ihr =>
      rw [wl_obj_node, wl_obj_node] at he
      have a1 := self_min hl (linksGe_of_gt hT.2.1)
      have a2 := self_min hr (linksGe_of_gt hT.2.2)
      rw [ihl hT.2.1 (by linarith), ihr hT.2.2 (by linarith)]

lemma opt_self {lam : ℝ} {T : CostTree} (hT : LinksGt lam T) : Opt lam T T :=
  ⟨wl_refl T, fun _ h => self_min h (linksGe_of_gt hT),
    fun _ h he => le_of_eq (congrArg numLeaves (self_strict h hT he)).symm⟩

lemma pruneAt_isPruning (θ : ℝ) : ∀ T : CostTree, IsPruning (pruneAt θ T) T
  | CostTree.leaf c => by simp only [pruneAt]; exact IsPruning.leaf c
  | CostTree.node c l r => by
      simp only [pruneAt]
      split_ifs
      · exact IsPruning.collapse c l r
      · exact IsPruning.node c (pruneAt_isPruning θ l) (pruneAt_isPruning θ r)

lemma pruneAt_obj {a : ℝ} : ∀ {T : CostTree}, LinksGe a T →
    objective a (pruneAt a T) = objective a T
  | CostTree.leaf c, _ => by simp only [pruneAt]
  | CostTree.node c l r, ⟨h, hl, hr⟩ => by
      simp only [pruneAt]
      split_ifs with hc
      · have he : link c l r = a := le_antisymm hc h
        have h1 := (link_ge_iff a c l r).1 h
        have h2 : objective a (CostTree.leaf c) ≤ objective a (CostTree.node c l r) := by
          have hd : (0 : ℝ) < (numLeaves (CostTree.node c l r) : ℝ) - 1 := by
            have := wl_numLeaves_pos l; have := wl_numLeaves_pos r
            simp only [numLeaves, Nat.cast_add]
            have : (1 : ℝ) ≤ numLeaves l := by exact_mod_cast wl_numLeaves_pos l
            have : (1 : ℝ) ≤ numLeaves r := by exact_mod_cast wl_numLeaves_pos r
            linarith
          unfold link at hc
          rw [div_le_iff₀ hd] at hc
          rw [wl_obj_leaf]; simp only [objective] at *; nlinarith
        linarith
      · rw [wl_obj_node, wl_obj_node, pruneAt_obj hl, pruneAt_obj hr]

lemma pruneAt_small {a : ℝ} {T P : CostTree} (hP : IsPruning P T) (hT : LinksGe a T)
    (he : objective a P = objective a T) : numLeaves (pruneAt a T) ≤ numLeaves P := by
  induction hP with
  | leaf c => simp [pruneAt]
  | collapse c l r =>
      simp only [pruneAt]
      split_ifs with hc
      · exact le_refl _
      · push_neg at hc
        have := (link_gt_iff a c l r).1 hc; linarith
  | @node c l l' r r' hl hr ihl ihr =>
      simp only [pruneAt]
      split_ifs with hc
      · simp only [numLeaves]; have := wl_numLeaves_pos l'; omega
      · rw [wl_obj_node, wl_obj_node] at he
        have a1 := self_min hl hT.2.1
        have a2 := self_min hr hT.2.2
        have := ihl hT.2.1 (by linarith)
        have := ihr hT.2.2 (by linarith)
        simp only [numLeaves]; omega

lemma opt_pruneAt {a : ℝ} {T : CostTree} (hT : LinksGe a T) : Opt a T (pruneAt a T) :=
  ⟨pruneAt_isPruning a T, fun _ h => (pruneAt_obj hT).symm ▸ self_min h hT,
    fun _ h he => pruneAt_small h hT (he.trans (pruneAt_obj hT))⟩

lemma omin_le_left {x y : Option ℝ} {a : ℝ} (h : omin x y = some a) :
    ∀ b, x = some b → a ≤ b := by
  intro b hb; subst hb
  cases y with
  | none => simp [omin] at h; rw [h]
  | some z => simp [omin] at h; rw [← h]; exact min_le_left _ _

lemma omin_le_right {x y : Option ℝ} {a : ℝ} (h : omin x y = some a) :
    ∀ b, y = some b → a ≤ b := by
  intro b hb; subst hb
  cases x with
  | none => simp [omin] at h; rw [h]
  | some z => simp [omin] at h; rw [← h]; exact min_le_right _ _

lemma omin_cases {x y : Option ℝ} {a : ℝ} (h : omin x y = some a) : x = some a ∨ y = some a := by
  cases x with
  | none => right; simpa [omin] using h
  | some u =>
    cases y with
    | none => left; simpa [omin] using h
    | some v =>
      simp only [omin, Option.some.injEq] at h
      rcases le_total u v with huv | huv
      · left; rw [min_eq_left huv] at h; rw [h]
      · right; rw [min_eq_right huv] at h; rw [h]

lemma linksGe_of_linkMin {a : ℝ} : ∀ {T : CostTree}, (∀ b, linkMin T = some b → a ≤ b) →
    LinksGe a T
  | CostTree.leaf _, _ => trivial
  | CostTree.node c l r, h => by
      obtain ⟨b, hb⟩ : ∃ b, linkMin (CostTree.node c l r) = some b := by
        simp only [linkMin]
        cases omin (linkMin l) (linkMin r) <;> simp [omin]
      have hab := h b hb
      simp only [linkMin] at hb
      refine ⟨hab.trans (omin_le_left hb _ rfl), linksGe_of_linkMin fun b' hb' => ?_,
        linksGe_of_linkMin fun b' hb' => ?_⟩
      · obtain ⟨d, hd⟩ : ∃ d, omin (linkMin l) (linkMin r) = some d := by
          rw [hb']; cases linkMin r <;> simp [omin]
        exact hab.trans ((omin_le_right hb d hd).trans (omin_le_left hd b' hb'))
      · obtain ⟨d, hd⟩ : ∃ d, omin (linkMin l) (linkMin r) = some d := by
          rw [hb']; cases linkMin l <;> simp [omin]
        exact hab.trans ((omin_le_right hb d hd).trans (omin_le_right hd b' hb'))

lemma linkMin_none_iff : ∀ T : CostTree, linkMin T = none ↔ ∃ c, T = CostTree.leaf c
  | CostTree.leaf c => by simp [linkMin]
  | CostTree.node c l r => by
      simp only [linkMin, reduceCtorEq, exists_false, iff_false]
      cases omin (linkMin l) (linkMin r) <;> simp [omin]

/-- pruning at the minimal link strictly reduces the number of leaves -/
lemma pruneAt_lt : ∀ {T : CostTree} {a : ℝ}, linkMin T = some a →
    numLeaves (pruneAt a T) < numLeaves T
  | CostTree.leaf _, _, h => by simp [linkMin] at h
  | CostTree.node c l r, a, h => by
      simp only [linkMin] at h
      simp only [pruneAt]
      split_ifs with hc
      · simp only [numLeaves]; have := wl_numLeaves_pos l; have := wl_numLeaves_pos r; omega
      · rcases omin_cases h with h1 | h1
        · simp only [Option.some.injEq] at h1; exact absurd h1.le hc
        · simp only [numLeaves]
          have pl := wl_numLeaves_le (pruneAt_isPruning a l)
          have pr := wl_numLeaves_le (pruneAt_isPruning a r)
          rcases omin_cases h1 with h2 | h2
          · have := pruneAt_lt h2; omega
          · have := pruneAt_lt h2; omega

lemma pruneSeq_leaf_or (T : CostTree) : ∀ i, (∃ c, pruneSeq T i = CostTree.leaf c) ∨
    numLeaves (pruneSeq T i) + i ≤ numLeaves T
  | 0 => by right; simp [pruneSeq]
  | i + 1 => by
      rcases pruneSeq_leaf_or T i with ⟨c, hc⟩ | h
      · left; refine ⟨c, ?_⟩; simp only [pruneSeq, pruneStep, hc, linkMin]
      · rcases hm : linkMin (pruneSeq T i) with _ | a
        · left; simp only [pruneSeq, pruneStep, hm]; exact (linkMin_none_iff _).1 hm
        · right; simp only [pruneSeq, pruneStep, hm]; have := pruneAt_lt hm; omega

theorem solution (lam : ℝ) (T Ts : CostTree)
    (hTs : IsPruning Ts T ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam Ts ≤ objective lam T') ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam T' = objective lam Ts →
        numLeaves Ts ≤ numLeaves T')) :
    (∃ c, pruneSeq T (numLeaves T - 1) = CostTree.leaf c) ∧
      ∃ i, i < numLeaves T ∧ pruneSeq T i = Ts := by
  have hn := wl_numLeaves_pos T
  have hend : ∃ c, pruneSeq T (numLeaves T - 1) = CostTree.leaf c := by
    rcases hm : linkMin (pruneSeq T (numLeaves T - 1)) with _ | a
    · exact (linkMin_none_iff _).1 hm
    · exfalso
      have h1 := pruneAt_lt hm
      have h2 := wl_numLeaves_pos (pruneAt a (pruneSeq T (numLeaves T - 1)))
      rcases pruneSeq_leaf_or T (numLeaves T - 1) with ⟨c, hc⟩ | h
      · rw [hc] at hm; simp [linkMin] at hm
      · omega
  refine ⟨hend, ?_⟩
  classical
  let good : ℕ → Prop := fun i => (∃ c, pruneSeq T i = CostTree.leaf c) ∨
    ∃ a, linkMin (pruneSeq T i) = some a ∧ lam < a
  have hex : ∃ i, good i := ⟨numLeaves T - 1, Or.inl hend⟩
  let i0 := Nat.find hex
  have hi0 : good i0 := Nat.find_spec hex
  have hi0le : i0 ≤ numLeaves T - 1 := Nat.find_min' hex (Or.inl hend)
  have hopt : ∀ j, j ≤ i0 → Opt lam (pruneSeq T j) Ts := by
    intro j
    induction j with
    | zero => intro _; exact hTs
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hng : ¬ good j := Nat.find_min hex (by omega)
      simp only [good, not_or, not_exists, not_and, not_lt] at hng
      rcases hm : linkMin (pruneSeq T j) with _ | a
      · exact absurd ((linkMin_none_iff _).1 hm) (fun ⟨c, hc⟩ => hng.1 c hc)
      · have hal : a ≤ lam := hng.2 a hm
        have hge : LinksGe a (pruneSeq T j) := linksGe_of_linkMin fun b hb => by
          rw [hm] at hb; simp only [Option.some.injEq] at hb; rw [hb]
        have hstep : pruneSeq T (j + 1) = pruneAt a (pruneSeq T j) := by
          simp only [pruneSeq, pruneStep, hm]
        have hA := opt_pruneAt hge
        rw [← hstep] at hA
        have hsub : IsPruning Ts (pruneSeq T (j + 1)) :=
          pruned_tree_lambda_nested a lam hal (pruneSeq T j) _ Ts hA hprev
        exact opt_restrict hprev (hstep ▸ pruneAt_isPruning a _) hsub
  refine ⟨i0, by omega, ?_⟩
  have hfin := hopt i0 le_rfl
  rcases hi0 with ⟨c, hc⟩ | ⟨a, hm, hla⟩
  · rw [hc] at hfin ⊢
    cases hfin.1 with
    | leaf => rfl
  · have hge : LinksGe a (pruneSeq T i0) := linksGe_of_linkMin fun b hb => by
      rw [hm] at hb; simp only [Option.some.injEq] at hb; rw [hb]
    exact opt_unique (opt_self (linksGt_of_ge_lt hla hge)) hfin
