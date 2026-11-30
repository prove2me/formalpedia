-- Prove2me | solution 1 for InflMaxAdapt.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:22.668639+00:00
-- url     : https://prove2.me/submissions/30fb2887-0907-4731-9c63-e2bdd0eae14d

import Mathlib
import Definitions.hex_9f.hex_e7.Def_InflMaxAdapt_kappa
import Theorems.hex_7f.hex_38.Thm_InflMaxAdapt_eq_2

open MeasureTheory

namespace IMAL5

open InflMaxAdapt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeWeight_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (E : Finset (Sym2 V)) :
    0 ≤ edgeWeight q E := by
  unfold edgeWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ => (hq e).1)
    (Finset.prod_nonneg fun e _ => by linarith [(hq e).2])

theorem sum_edgeWeight (q : Sym2 V → ℝ) : ∑ E : Finset (Sym2 V), edgeWeight q E = 1 := by
  have h := Finset.prod_add q (fun e => 1 - q e) (Finset.univ : Finset (Sym2 V))
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  unfold edgeWeight
  exact h.symm

theorem edgeProb_eq_sum (q : Sym2 V → ℝ) (ev : Finset (Sym2 V) → Prop) [DecidablePred ev] :
    edgeProb q ev = ∑ E, if ev E then edgeWeight q E else 0 := by
  unfold edgeProb
  congr
  funext E
  congr

theorem edgeProb_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : 0 ≤ edgeProb q ev := by
  unfold edgeProb
  exact Finset.sum_nonneg fun E _ => by split_ifs <;> simp [edgeWeight_nonneg q hq]

theorem edgeProb_le_one (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : edgeProb q ev ≤ 1 := by
  classical
  unfold edgeProb
  calc (∑ E : Finset (Sym2 V), if ev E then edgeWeight q E else 0)
      ≤ ∑ E : Finset (Sym2 V), edgeWeight q E := by
        refine Finset.sum_le_sum fun E _ => ?_
        split_ifs <;> simp [edgeWeight_nonneg q hq]
    _ = 1 := sum_edgeWeight q

theorem edgeProb_mono (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (P Q : Finset (Sym2 V) → Prop) (h : ∀ E, P E → Q E) : edgeProb q P ≤ edgeProb q Q := by
  classical
  rw [edgeProb_eq_sum, edgeProb_eq_sum]
  refine Finset.sum_le_sum fun E _ => ?_
  by_cases hP : P E
  · simp [hP, h E hP]
  · simp only [hP, if_false]; split_ifs <;> simp [edgeWeight_nonneg q hq]

theorem edgeProb_congr (q : Sym2 V → ℝ) (P Q : Finset (Sym2 V) → Prop) (h : ∀ E, P E ↔ Q E) :
    edgeProb q P = edgeProb q Q := by
  have : P = Q := funext fun E => propext (h E)
  rw [this]

theorem edgeProb_split (q : Sym2 V → ℝ) (P Q : Finset (Sym2 V) → Prop) :
    edgeProb q P = edgeProb q (fun E => P E ∧ Q E) + edgeProb q (fun E => P E ∧ ¬ Q E) := by
  classical
  rw [edgeProb_eq_sum, edgeProb_eq_sum, edgeProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hP : P E <;> by_cases hQ : Q E <;> simp [hP, hQ]
/-! ### The augmented instance: a new vertex `none` joined to every vertex of `S` with probability one -/

/-- edge probabilities of the augmented instance on `Option V`, as a function of the endpoints -/
def augF (q : Sym2 V → ℝ) (S : Finset V) : Option V → Option V → ℝ
  | some x, some y => q s(x, y)
  | none, some y => if y ∈ S then 1 else 0
  | some x, none => if x ∈ S then 1 else 0
  | none, none => 0

theorem augF_symm (q : Sym2 V → ℝ) (S : Finset V) (a b : Option V) :
    augF q S a b = augF q S b a := by
  cases a <;> cases b <;> simp [augF, Sym2.eq_swap]

def augQ (q : Sym2 V → ℝ) (S : Finset V) : Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨augF q S, augF_symm q S⟩

theorem augQ_mk (q : Sym2 V → ℝ) (S : Finset V) (a b : Option V) :
    augQ q S s(a, b) = augF q S a b := rfl

theorem augQ_map (q : Sym2 V → ℝ) (S : Finset V) (e : Sym2 V) :
    augQ q S (Sym2.map some e) = q e := by
  induction e using Sym2.ind with
  | _ a b => rfl

theorem augQ_bounds (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (S : Finset V) :
    ∀ e, 0 ≤ augQ q S e ∧ augQ q S e ≤ 1 := by
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    rw [augQ_mk]
    cases a <;> cases b <;> simp only [augF] <;> first
      | exact hq _
      | (split_ifs <;> norm_num)
      | norm_num

/-- the deterministic edges from `none` to `S` -/
def augZ (S : Finset V) : Finset (Sym2 (Option V)) := S.image fun s => s(none, some s)

def someEmb : Sym2 V ↪ Sym2 (Option V) :=
  ⟨Sym2.map some, Sym2.map.injective (Option.some_injective V)⟩

/-- the augmented live edge set -/
def liftE (S : Finset V) (E : Finset (Sym2 V)) : Finset (Sym2 (Option V)) :=
  E.map someEmb ∪ augZ S

theorem none_mem_of_mem_augZ {S : Finset V} {e : Sym2 (Option V)} (h : e ∈ augZ S) : none ∈ e := by
  unfold augZ at h
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp h
  exact Sym2.mem_mk_left _ _

theorem none_not_mem_map (e : Sym2 V) : none ∉ Sym2.map some e := by
  induction e using Sym2.ind with
  | _ a b => simp

theorem map_mem_liftE (S : Finset V) (E : Finset (Sym2 V)) (e : Sym2 V) :
    Sym2.map some e ∈ liftE S E ↔ e ∈ E := by
  unfold liftE
  rw [Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨e', he', h⟩ | h)
    · have : e' = e := someEmb.injective h
      rw [← this]; exact he'
    · exact absurd (none_mem_of_mem_augZ h) (none_not_mem_map e)
  · intro h; exact Or.inl ⟨e, h, rfl⟩

theorem noneInc_mem_liftE (S : Finset V) (E : Finset (Sym2 V)) {e : Sym2 (Option V)}
    (he : none ∈ e) : e ∈ liftE S E ↔ e ∈ augZ S := by
  unfold liftE
  rw [Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨e', -, h⟩ | h)
    · subst h; exact absurd he (none_not_mem_map e')
    · exact h
  · exact Or.inr

theorem exists_map_of_none_not_mem (e : Sym2 (Option V)) (he : none ∉ e) :
    ∃ e' : Sym2 V, Sym2.map some e' = e := by
  induction e using Sym2.ind with
  | _ a b =>
    cases a with
    | none => exact absurd (Sym2.mem_mk_left _ _) he
    | some x =>
      cases b with
      | none => exact absurd (Sym2.mem_mk_right _ _) he
      | some y => exact ⟨s(x, y), rfl⟩

theorem augQ_noneInc (q : Sym2 V → ℝ) (S : Finset V) {e : Sym2 (Option V)} (he : none ∈ e) :
    augQ q S e = if e ∈ augZ S then 1 else 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [augQ_mk]
    unfold augZ
    cases a with
    | none =>
      cases b with
      | none => simp [augF]
      | some y =>
        simp only [augF, Finset.mem_image]
        by_cases hy : y ∈ S
        · simp only [hy, if_true]
          rw [if_pos ⟨y, hy, rfl⟩]
        · simp only [hy, if_false]
          rw [if_neg]
          rintro ⟨s, hs, h⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨-, h⟩ | ⟨h, -⟩
          · cases h; exact hy hs
          · cases h
    | some x =>
      cases b with
      | none =>
        simp only [augF, Finset.mem_image]
        by_cases hx : x ∈ S
        · simp only [hx, if_true]
          rw [if_pos ⟨x, hx, Sym2.eq_swap⟩]
        · simp only [hx, if_false]
          rw [if_neg]
          rintro ⟨s, hs, h⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h, -⟩ | ⟨-, h⟩
          · cases h
          · cases h; exact hx hs
      | some y => exact absurd he (by simp)

theorem edgeWeight_eq_prod (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) :
    edgeWeight q E = ∏ e, if e ∈ E then q e else 1 - q e := by
  classical
  unfold edgeWeight
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext e; simp
  · congr 1; ext e; simp

theorem edgeWeight_eq_prod' {W : Type} [Fintype W] [DecidableEq W] (q : Sym2 W → ℝ)
    (E : Finset (Sym2 W)) :
    edgeWeight q E = ∏ e, if e ∈ E then q e else 1 - q e := by
  classical
  unfold edgeWeight
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext e; simp
  · congr 1; ext e; simp

/-- product over `Sym2 (Option V)` split into the pairs inside `V` and the pairs at `none` -/
theorem prod_split (F : Sym2 (Option V) → ℝ) :
    ∏ e, F e = (∏ e : Sym2 V, F (Sym2.map some e)) *
      ∏ e ∈ Finset.univ.filter (fun e : Sym2 (Option V) => none ∈ e), F e := by
  classical
  rw [← Finset.prod_filter_not_mul_prod_filter (Finset.univ) (fun e : Sym2 (Option V) => none ∈ e)]
  congr 1
  have : Finset.univ.filter (fun e : Sym2 (Option V) => ¬ none ∈ e) =
      Finset.univ.map someEmb := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro he
      obtain ⟨e', h⟩ := exists_map_of_none_not_mem e he
      exact ⟨e', h⟩
    · rintro ⟨e', -, rfl⟩; exact none_not_mem_map e'
  rw [this, Finset.prod_map]
  rfl

theorem weight_liftE (q : Sym2 V → ℝ) (S : Finset V) (E : Finset (Sym2 V)) :
    edgeWeight (augQ q S) (liftE S E) = edgeWeight q E := by
  classical
  rw [edgeWeight_eq_prod', edgeWeight_eq_prod, prod_split]
  have h2 : ∏ e ∈ Finset.univ.filter (fun e : Sym2 (Option V) => none ∈ e),
      (if e ∈ liftE S E then augQ q S e else 1 - augQ q S e) = 1 := by
    refine Finset.prod_eq_one fun e he => ?_
    rw [Finset.mem_filter] at he
    have hm := noneInc_mem_liftE S E he.2
    rw [augQ_noneInc q S he.2]
    simp only [hm]
    split_ifs <;> norm_num
  rw [h2, mul_one]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_mem_liftE, augQ_map]

theorem weight_not_lift (q : Sym2 V → ℝ) (S : Finset V) (E' : Finset (Sym2 (Option V)))
    (h : E' ∉ Set.range (liftE S)) : edgeWeight (augQ q S) E' = 0 := by
  classical
  -- some pair at `none` has the wrong state
  have : ∃ e, none ∈ e ∧ ¬ (e ∈ E' ↔ e ∈ augZ S) := by
    by_contra hne
    push Not at hne
    apply h
    refine ⟨Finset.univ.filter (fun e : Sym2 V => Sym2.map some e ∈ E'), ?_⟩
    ext e
    by_cases he : none ∈ e
    · rw [noneInc_mem_liftE _ _ he, hne e he]
    · obtain ⟨e', rfl⟩ := exists_map_of_none_not_mem e he
      rw [map_mem_liftE]; simp
  obtain ⟨e, he, hne⟩ := this
  rw [edgeWeight_eq_prod']
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  rw [augQ_noneInc q S he]
  by_cases h1 : e ∈ E' <;> by_cases h2 : e ∈ augZ S <;> simp_all

theorem liftE_injective (S : Finset V) : Function.Injective (liftE S) := by
  intro E₁ E₂ h
  ext e
  rw [← map_mem_liftE S E₁, ← map_mem_liftE S E₂, h]

/-- **Transfer**: probabilities in the augmented instance are probabilities of the lifted events. -/
theorem edgeProb_aug (q : Sym2 V → ℝ) (S : Finset V) (ev : Finset (Sym2 (Option V)) → Prop) :
    edgeProb (augQ q S) ev = edgeProb q (fun E => ev (liftE S E)) := by
  classical
  rw [edgeProb_eq_sum, edgeProb_eq_sum]
  symm
  refine Fintype.sum_of_injective (liftE S) (liftE_injective S) _ _ ?_ ?_
  · intro E' hE'
    rw [weight_not_lift q S E' hE']; simp
  · intro E
    rw [weight_liftE]

/-! ### Connectivity in the augmented graph -/

theorem conn_lift (S : Finset V) (E : Finset (Sym2 V)) {a b : V} (h : Conn E a b) :
    Conn (liftE S E) (some a) (some b) := by
  unfold Conn at *
  let φ : SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) →g
      SimpleGraph.fromEdgeSet (liftE S E : Set (Sym2 (Option V))) :=
    ⟨some, fun {x y} hxy => by
      rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
      refine ⟨?_, fun h => hxy.2 (Option.some_injective V h)⟩
      have := (map_mem_liftE S E s(x, y)).mpr hxy.1
      simpa using this⟩
  exact h.map φ

theorem conn_some_none (S : Finset V) (E : Finset (Sym2 V)) {s : V} (hs : s ∈ S) :
    Conn (liftE S E) (some s) none := by
  unfold Conn
  refine SimpleGraph.Adj.reachable ?_
  rw [SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, by simp⟩
  show s(some s, none) ∈ liftE S E
  unfold liftE augZ
  rw [Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨s, hs, Sym2.eq_swap⟩

theorem connSet_lift (S : Finset V) (E : Finset (Sym2 V)) {a : V} (h : ConnSet E a S) :
    Conn (liftE S E) (some a) none := by
  obtain ⟨s, hs, h⟩ := h
  exact (conn_lift S E h).trans (conn_some_none S E hs)

/-- what a connection in the augmented graph means in the original one -/
def augR (E : Finset (Sym2 V)) (S : Finset V) (a : V) : Option V → Prop
  | some b => Conn E a b ∨ (ConnSet E a S ∧ ConnSet E b S)
  | none => ConnSet E a S

theorem conn_aug_inv (S : Finset V) (E : Finset (Sym2 V)) (a : V) (y : Option V)
    (h : Conn (liftE S E) (some a) y) : augR E S a y := by
  unfold Conn at h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @tail y w hrt hadj ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨hmem, hne⟩ := hadj
    cases y with
    | none =>
      cases w with
      | none => exact absurd rfl hne
      | some w =>
        have hz := (noneInc_mem_liftE S E (Sym2.mem_mk_left _ _)).mp hmem
        unfold augZ at hz
        obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp hz
        rw [Sym2.eq_iff] at hsw
        have hw : w ∈ S := by
          rcases hsw with ⟨-, h⟩ | ⟨h, -⟩
          · cases h; exact hs
          · cases h
        exact Or.inr ⟨ih, w, hw, SimpleGraph.Reachable.refl _⟩
    | some y =>
      cases w with
      | none =>
        have hz := (noneInc_mem_liftE S E (Sym2.mem_mk_right _ _)).mp hmem
        unfold augZ at hz
        obtain ⟨s, hs, hsw⟩ := Finset.mem_image.mp hz
        rw [Sym2.eq_iff] at hsw
        have hy : y ∈ S := by
          rcases hsw with ⟨h, -⟩ | ⟨-, h⟩
          · cases h
          · cases h; exact hs
        rcases ih with h1 | ⟨h1, -⟩
        · exact ⟨y, hy, h1⟩
        · exact h1
      | some w =>
        have hE : s(y, w) ∈ E := (map_mem_liftE S E s(y, w)).mp hmem
        have hyw : y ≠ w := fun h => hne (by rw [h])
        have hadj : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj y w := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hE, hyw⟩
        rcases ih with h1 | ⟨h1, s, hs, h2⟩
        · exact Or.inl (h1.trans hadj.reachable)
        · exact Or.inr ⟨h1, s, hs, hadj.reachable.symm.trans h2⟩

theorem conn_aug_none_iff (S : Finset V) (E : Finset (Sym2 V)) (a : V) :
    Conn (liftE S E) (some a) none ↔ ConnSet E a S :=
  ⟨fun h => conn_aug_inv S E a none h, connSet_lift S E⟩

theorem conn_aug_some_iff (S : Finset V) (E : Finset (Sym2 V)) (a b : V) :
    Conn (liftE S E) (some a) (some b) ↔ Conn E a b ∨ (ConnSet E a S ∧ ConnSet E b S) := by
  constructor
  · exact conn_aug_inv S E a (some b)
  · rintro (h | ⟨h1, h2⟩)
    · exact conn_lift S E h
    · exact (connSet_lift S E h1).trans (connSet_lift S E h2).symm

theorem real5 (a c d B K : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hK : 0 ≤ K) (had : a ≤ d)
    (hB : B = d + c) (h : d ^ 2 ≤ 8 * B * K) : a ^ 2 ≤ 8 * (a + c) * K := by
  subst hB
  have hd : 0 ≤ d := ha.trans had
  have h1 : a ^ 2 * (d + c) ≤ d ^ 2 * (a + c) := by
    nlinarith [mul_nonneg (mul_nonneg ha hd) (sub_nonneg.mpr had), mul_nonneg hc
      (mul_nonneg (sub_nonneg.mpr had) (add_nonneg ha hd))]
  rcases (add_nonneg hd hc).eq_or_lt with h0 | hpos
  · have : d = 0 := by linarith
    have : a = 0 := le_antisymm (this ▸ had) ha
    subst this; nlinarith
  · refine le_of_mul_le_mul_right ?_ hpos
    calc a ^ 2 * (d + c) ≤ d ^ 2 * (a + c) := h1
      _ ≤ (8 * (d + c) * K) * (a + c) := mul_le_mul_of_nonneg_right h (add_nonneg ha hc)
      _ = 8 * (a + c) * K * (d + c) := by ring

end IMAL5

open IMAL5 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (u v : V) (S : Finset V) :
    edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) ^ 2 ≤
      8 * edgeProb q (fun E => Conn E u v) * kappa q S v * kappa q S u := by
  have e2 := eq_2 (augQ q S) (augQ_bounds q hq S) (some u) (some v) none
  have hd : edgeProb (augQ q S) (fun E => Conn E (some u) none ∧ Conn E (some v) none) =
      edgeProb q (fun E => ConnSet E u S ∧ ConnSet E v S) := by
    rw [edgeProb_aug]
    exact edgeProb_congr _ _ _ fun E => by rw [conn_aug_none_iff, conn_aug_none_iff]
  have hB : edgeProb (augQ q S) (fun E => Conn E (some u) (some v)) =
      edgeProb q (fun E => Conn E u v ∨ (ConnSet E u S ∧ ConnSet E v S)) := by
    rw [edgeProb_aug]
    exact edgeProb_congr _ _ _ fun E => conn_aug_some_iff S E u v
  have hku : edgeProb (augQ q S) (fun E => Conn E (some u) none) = kappa q S u := by
    rw [edgeProb_aug]
    exact edgeProb_congr _ _ _ fun E => conn_aug_none_iff S E u
  have hkv : edgeProb (augQ q S) (fun E => Conn E (some v) none) = kappa q S v := by
    rw [edgeProb_aug]
    exact edgeProb_congr _ _ _ fun E => conn_aug_none_iff S E v
  rw [hd, hB, hku, hkv] at e2
  -- `P(u ↔ v ∨ (u ↔ S ∧ v ↔ S)) = d + c`
  have hBsplit : edgeProb q (fun E => Conn E u v ∨ (ConnSet E u S ∧ ConnSet E v S)) =
      edgeProb q (fun E => ConnSet E u S ∧ ConnSet E v S) +
        edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) := by
    rw [edgeProb_split q _ (fun E => ConnSet E u S ∧ ConnSet E v S)]
    congr 1
    · exact edgeProb_congr _ _ _ fun E => by tauto
    · refine edgeProb_congr _ _ _ fun E => ?_
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · refine ⟨h1, fun hu => h2 ⟨hu, ?_⟩⟩
          obtain ⟨s, hs, h⟩ := hu; exact ⟨s, hs, h1.symm.trans h⟩
        · exact absurd h1 h2
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, fun h => h2 h.1⟩
  have hb : edgeProb q (fun E => Conn E u v) =
      edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) +
        edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) := by
    rw [edgeProb_split q (fun E => Conn E u v) (fun E => ConnSet E u S)]
    congr 1
    refine edgeProb_congr q _ _ fun E => ?_
    constructor
    · rintro ⟨h, s, hs, hus⟩; exact ⟨h, s, hs, h.symm.trans hus⟩
    · rintro ⟨h, s, hs, hvs⟩; exact ⟨h, s, hs, h.trans hvs⟩
  have had : edgeProb q (fun E => Conn E u v ∧ ConnSet E v S) ≤
      edgeProb q (fun E => ConnSet E u S ∧ ConnSet E v S) := by
    refine edgeProb_mono q hq _ _ fun E ⟨h, s, hs, hvs⟩ => ⟨⟨s, hs, h.trans hvs⟩, s, hs, hvs⟩
  have hkv0 : 0 ≤ kappa q S v := edgeProb_nonneg q hq _
  have hku0 : 0 ≤ kappa q S u := edgeProb_nonneg q hq _
  have key := real5 (edgeProb q (fun E => Conn E u v ∧ ConnSet E v S))
    (edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S))
    (edgeProb q (fun E => ConnSet E u S ∧ ConnSet E v S))
    (edgeProb q (fun E => Conn E u v ∨ (ConnSet E u S ∧ ConnSet E v S)))
    (kappa q S v * kappa q S u) (edgeProb_nonneg q hq _) (edgeProb_nonneg q hq _)
    (mul_nonneg hkv0 hku0) had hBsplit (e2.trans (le_of_eq (by ring)))
  rw [hb]
  exact key.trans (le_of_eq (by ring))
