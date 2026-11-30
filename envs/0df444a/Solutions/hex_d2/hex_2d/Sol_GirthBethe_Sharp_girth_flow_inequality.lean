-- Prove2me | solution 1 for GirthBethe.Sharp.girth_flow_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:42:25.982134+00:00
-- url     : https://prove2.me/submissions/658a962f-197c-4007-9805-7dbebdf8c9e2

import Mathlib
import Definitions.hex_bd.hex_4c.Def_GirthBethe_Sharp_FlowNetwork
import Theorems.hex_6d.hex_06.Thm_GirthBethe_Sharp_local_transfer_coefficients
import Theorems.hex_a6.hex_65.Thm_GirthBethe_Sharp_auxiliary_flow_value

open Finset

namespace GBx_P46

variable {V : Type*} {G : SimpleGraph V}

/-- non-backtracking walk -/
def NB {u v : V} (w : G.Walk u v) : Prop :=
  ∀ i, i + 2 ≤ w.length → w.getVert (i + 2) ≠ w.getVert i

lemma NB_tail {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (hp : NB (SimpleGraph.Walk.cons h p)) :
    NB p := by
  intro i hi
  have := hp (i + 1) (by simp; omega)
  simpa [SimpleGraph.Walk.getVert_cons_succ] using this

lemma NB_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (hp : NB p)
    (h1 : p.length = 0 ∨ p.getVert 1 ≠ u) : NB (SimpleGraph.Walk.cons h p) := by
  intro i hi
  rcases i with _ | i
  · rcases h1 with h1 | h1
    · simp at hi; omega
    · simpa [SimpleGraph.Walk.getVert_cons_succ] using h1
  · have := hp i (by simp at hi; omega)
    simpa [SimpleGraph.Walk.getVert_cons_succ] using this

lemma edge_in_path {u v : V} (q : G.Walk v u) (hq : q.IsPath) (he : s(u, v) ∈ q.edges) :
    q.length = 1 := by
  cases q with
  | nil => simp at he
  | cons h' q' =>
    rename_i x
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exact absurd q'.start_mem_support hq.2
      · have := SimpleGraph.Walk.isPath_iff_eq_nil.mp hq.1
        subst this; simp
    · exact absurd (q'.snd_mem_support_of_mem_edges he) hq.2

lemma path_of_NB [DecidableEq V] (g : ℕ) (hg : (g : ℕ∞) ≤ G.egirth) :
    ∀ {u v : V} (w : G.Walk u v), NB w → w.length < g → w.IsPath := by
  intro u v w
  induction w with
  | nil => intros; exact SimpleGraph.Walk.IsPath.nil
  | cons h p ih =>
    rename_i a b c
    intro hnb hlen
    have hp : p.IsPath := ih (NB_tail h p hnb) (by simp at hlen; omega)
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hp, fun hu => ?_⟩
    set q := p.takeUntil a hu with hqdef
    have hqp : q.IsPath := hp.takeUntil hu
    have hql : q.length ≤ p.length := p.length_takeUntil_le_length hu
    have hspec : q.append (p.dropUntil a hu) = p := p.take_spec hu
    rcases Nat.lt_or_ge q.length 2 with h2 | h2
    · interval_cases hq : q.length
      · exact h.ne (SimpleGraph.Walk.eq_of_length_eq_zero hq).symm
      · have h1 : p.getVert 1 = a := by
          rw [← hspec, SimpleGraph.Walk.getVert_append', if_pos (by omega)]
          have := q.getVert_length; rwa [hq] at this
        have := hnb 0 (by simp; omega)
        simp [SimpleGraph.Walk.getVert_cons_succ] at this
        exact this h1
    · have hcyc : (SimpleGraph.Walk.cons h q).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        exact ⟨hqp, fun he => by have := edge_in_path q hqp he; omega⟩
      have := SimpleGraph.egirth_le_length hcyc
      have h3 : ((SimpleGraph.Walk.cons h q).length : ℕ∞) < g := by
        simp at hlen ⊢; exact_mod_cast (by omega : q.length + 1 < g)
      exact absurd (lt_of_le_of_lt (hg.trans this) h3) (lt_irrefl _)

lemma closed_NB_long [DecidableEq V] (g : ℕ) (hg : (g : ℕ∞) ≤ G.egirth) {u : V} (w : G.Walk u u) (hw : NB w)
    (h1 : 1 ≤ w.length) : g ≤ w.length := by
  by_contra hlt
  have := SimpleGraph.Walk.isPath_iff_eq_nil.mp (path_of_NB g hg w hw (by omega))
  subst this; simp at h1


section Net
open GirthBethe.Sharp
open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R]

lemma adjLR {E : Finset (L × R)} (e : Edge E) : (toGraph E).Adj (Sum.inl e.1.1) (Sum.inr e.1.2) := by
  simp only [toGraph, SimpleGraph.fromRel_adj]
  exact ⟨Sum.inl_ne_inr, Or.inl ⟨_, _, rfl, rfl, e.2⟩⟩

/-- Reachability of a departure node at `star` with `k` minus-traversals. -/
inductive Reach (E : Finset (L × R)) (star : L) : ℕ → AuxNode E → Prop
  | dep (f : Edge E) (hf : f.1.1 = star) (k : ℕ) : Reach E star k (.inc f .left .plus)
  | plusT (e : Edge E) (k : ℕ) : Reach E star k (.inc e .right .plus) →
      Reach E star k (.inc e .left .plus)
  | transL (e f : Edge E) (k : ℕ) : e ≠ f → e.1.1 = f.1.1 → Reach E star k (.inc f .left .plus) →
      Reach E star k (.inc e .left .minus)
  | transR (e f : Edge E) (k : ℕ) : e ≠ f → e.1.2 = f.1.2 → Reach E star k (.inc e .right .minus) →
      Reach E star k (.inc f .right .plus)
  | minusT (e : Edge E) (k : ℕ) : Reach E star k (.inc e .left .minus) →
      Reach E star (k + 1) (.inc e .right .minus)

/-- What reachability gives in the graph. -/
def Lift (E : Finset (L × R)) (star : L) (k : ℕ) : AuxNode E → Prop
  | .inc e .left .plus => ∀ (x0 a : L ⊕ R) (rw : (toGraph E).Walk x0 a), x0 = Sum.inl e.1.1 → NB rw →
      (rw.length = 0 ∨ rw.getVert 1 ≠ Sum.inr e.1.2) →
      ∃ w : (toGraph E).Walk (Sum.inl star) a, NB w ∧ rw.length ≤ w.length ∧ w.length ≤ rw.length + 2 * k
  | .inc e .right .plus => ∀ (x0 a : L ⊕ R) (rw : (toGraph E).Walk x0 a), x0 = Sum.inr e.1.2 → NB rw →
      1 ≤ rw.length → rw.getVert 1 = Sum.inl e.1.1 →
      ∃ w : (toGraph E).Walk (Sum.inl star) a, NB w ∧ rw.length ≤ w.length ∧
        w.length + 1 ≤ rw.length + 2 * k
  | .inc e .right .minus => ∀ (x0 a : L ⊕ R) (rw : (toGraph E).Walk x0 a), x0 = Sum.inr e.1.2 → NB rw →
      (rw.length = 0 ∨ rw.getVert 1 ≠ Sum.inl e.1.1) →
      ∃ w : (toGraph E).Walk (Sum.inl star) a, NB w ∧ rw.length ≤ w.length ∧
        w.length + 1 ≤ rw.length + 2 * k
  | .inc e .left .minus => ∀ (x0 a : L ⊕ R) (rw : (toGraph E).Walk x0 a), x0 = Sum.inl e.1.1 → NB rw →
      1 ≤ rw.length → rw.getVert 1 = Sum.inr e.1.2 →
      ∃ w : (toGraph E).Walk (Sum.inl star) a, NB w ∧ rw.length ≤ w.length ∧ w.length ≤ rw.length + 2 * k
  | _ => True

lemma ne_snd {E : Finset (L × R)} {e f : Edge E} (hne : e ≠ f) (h1 : e.1.1 = f.1.1) : e.1.2 ≠ f.1.2 :=
  fun h2 => hne (Subtype.ext (Prod.ext h1 h2))

lemma ne_fst {E : Finset (L × R)} {e f : Edge E} (hne : e ≠ f) (h2 : e.1.2 = f.1.2) : e.1.1 ≠ f.1.1 :=
  fun h1 => hne (Subtype.ext (Prod.ext h1 h2))

lemma lift_of_reach {E : Finset (L × R)} {star : L} {k : ℕ} {x : AuxNode E}
    (h : Reach E star k x) : Lift E star k x := by
  induction h with
  | dep f hf k =>
    intro x0 a rw hx0 hnb _
    subst hx0; subst hf
    exact ⟨rw, hnb, le_rfl, by omega⟩
  | plusT e k _ ih =>
    intro x0 a rw hx0 hnb hc
    subst hx0
    obtain ⟨w, hw, h1, h2⟩ := ih _ a (SimpleGraph.Walk.cons (adjLR e).symm rw) rfl
      (NB_cons _ _ hnb hc) (by simp) (by simp [SimpleGraph.Walk.getVert_cons_succ])
    exact ⟨w, hw, by simp at h1; omega, by simp at h2; omega⟩
  | transL e f k hne heq _ ih =>
    intro x0 a rw hx0 hnb hl hg1
    obtain ⟨w, hw, h1, h2⟩ := ih x0 a rw (by rw [hx0, heq]) hnb
      (Or.inr (by rw [hg1]; exact fun h => ne_snd hne heq (Sum.inr_injective h)))
    exact ⟨w, hw, h1, h2⟩
  | transR e f k hne heq _ ih =>
    intro x0 a rw hx0 hnb hl hg1
    obtain ⟨w, hw, h1, h2⟩ := ih x0 a rw (by rw [hx0, heq]) hnb
      (Or.inr (by rw [hg1]; exact fun h => ne_fst hne heq (Sum.inl_injective h).symm))
    exact ⟨w, hw, h1, h2⟩
  | minusT e k _ ih =>
    intro x0 a rw hx0 hnb hc
    subst hx0
    obtain ⟨w, hw, h1, h2⟩ := ih _ a (SimpleGraph.Walk.cons (adjLR e) rw) rfl
      (NB_cons _ _ hnb hc) (by simp) (by simp [SimpleGraph.Walk.getVert_cons_succ])
    exact ⟨w, hw, by simp at h1; omega, by simp at h2; omega⟩

lemma no_short_return {E : Finset (L × R)} {star : L} (g : ℕ)
    (hg : (g : ℕ∞) ≤ (toGraph E).egirth) (e : Edge E) (he : e.1.1 = star) {k : ℕ}
    (h : Reach E star k (.inc e .right .plus)) : g ≤ 2 * k := by
  have hl := lift_of_reach h
  subst he
  obtain ⟨w, hw, h1, h2⟩ := hl _ _ (SimpleGraph.Walk.cons (adjLR e).symm SimpleGraph.Walk.nil) rfl
    (by intro i hi; simp at hi) (by simp) (by simp [SimpleGraph.Walk.getVert_cons_succ])
  simp at h1 h2
  have := closed_NB_long g hg w hw (by omega)
  omega

def P0 {E : Finset (L × R)} (star : L) : AuxNode E → Prop
  | .inc e .left _ => e.1.1 = star
  | .inc _ .right _ => False
  | _ => True

lemma reach_zero {E : Finset (L × R)} {star : L} {k : ℕ} {x : AuxNode E}
    (h : Reach E star k x) : k = 0 → P0 star x := by
  induction h with
  | dep f hf k => intro; exact hf
  | plusT e k _ ih => intro hk; exact (ih hk).elim
  | transL e f k hne heq _ ih => intro hk; exact heq.trans (ih hk)
  | transR e f k hne heq _ ih => intro hk; exact (ih hk).elim
  | minusT e k _ ih => intro hk; omega

/-- The potential. -/
noncomputable def dpot (E : Finset (L × R)) (star : L) (g : ℕ) (x : AuxNode E) : ℕ :=
  (Finset.range (g / 2 + 1)).sup (fun k => if Reach E star k x then g - 2 * k else 0)

lemma le_dpot {E : Finset (L × R)} {star : L} {g k : ℕ} {x : AuxNode E} (h : Reach E star k x) :
    g - 2 * k ≤ dpot E star g x := by
  by_cases hk : k ≤ g / 2
  · have := Finset.le_sup (f := fun k => if Reach E star k x then g - 2 * k else 0)
      (Finset.mem_range.mpr (by omega : k < g / 2 + 1))
    unfold dpot; rw [if_pos h] at this; exact this
  · omega

lemma dpot_le {E : Finset (L × R)} {star : L} {g M : ℕ} {x : AuxNode E}
    (h : ∀ k, Reach E star k x → g - 2 * k ≤ M) : dpot E star g x ≤ M := by
  unfold dpot
  refine Finset.sup_le fun k _ => ?_
  split_ifs with hr
  · exact h k hr
  · exact Nat.zero_le _

lemma dpot_le_g {E : Finset (L × R)} {star : L} {g : ℕ} {x : AuxNode E} : dpot E star g x ≤ g :=
  dpot_le fun _ _ => Nat.sub_le _ _


/-- arc costs -/
noncomputable def cost {E : Finset (L × R)} (g : ℕ) (star : L) : AuxNode E → AuxNode E → ℝ
  | .inc e .left .plus, .inc _ .right .plus => if e.1.1 = star then -(g : ℝ) else 0
  | .inc _ .right .minus, .inc _ .left .minus => 2
  | .src, .inc e .left .plus => ((g : ℝ) - 2) + if e.1.1 = star then 2 else 0
  | _, _ => 0

variable {E : Finset (L × R)} {star : L} {g : ℕ}

lemma dpot_src : dpot E star g AuxNode.src = 0 :=
  Nat.eq_zero_of_le_zero (dpot_le fun k hk => by cases hk)

lemma dpot_snk : dpot E star g AuxNode.snk = 0 :=
  Nat.eq_zero_of_le_zero (dpot_le fun k hk => by cases hk)

lemma arc_src (hg4 : 4 ≤ g) (f : Edge E) :
    (dpot E star g (.inc f .left .plus) : ℝ) - dpot E star g AuxNode.src ≤
      cost g star AuxNode.src (.inc f .left .plus) := by
  simp only [cost, dpot_src, Nat.cast_zero, sub_zero]
  split_ifs with hf
  · have : (dpot E star g (.inc f .left .plus) : ℝ) ≤ g := by exact_mod_cast dpot_le_g
    linarith
  · have hle : dpot E star g (.inc f .left .plus) ≤ g - 2 := dpot_le fun k hk => by
      have : k ≠ 0 := fun hk0 => hf (reach_zero hk hk0)
      omega
    have h2 : ((g - 2 : ℕ) : ℝ) = (g : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have : (dpot E star g (.inc f .left .plus) : ℝ) ≤ (g : ℝ) - 2 := by
      rw [← h2]; exact_mod_cast hle
    linarith

lemma arc_snk (e : Edge E) :
    (dpot E star g AuxNode.snk : ℝ) - dpot E star g (.inc e .right .plus) ≤
      cost g star (.inc e .right .plus) AuxNode.snk := by
  simp only [cost, dpot_snk, Nat.cast_zero]
  linarith [(Nat.cast_nonneg (dpot E star g (.inc e .right .plus)) : (0:ℝ) ≤ _)]

lemma arc_plus (hg : (g : ℕ∞) ≤ (toGraph E).egirth) (e : Edge E) :
    (dpot E star g (.inc e .right .plus) : ℝ) - dpot E star g (.inc e .left .plus) ≤
      cost g star (.inc e .left .plus) (.inc e .right .plus) := by
  simp only [cost]
  split_ifs with he
  · have h1 : dpot E star g (.inc e .left .plus) = g :=
      le_antisymm dpot_le_g (by simpa using le_dpot (g := g) (Reach.dep e he 0))
    have h2 : dpot E star g (.inc e .right .plus) = 0 :=
      Nat.eq_zero_of_le_zero (dpot_le fun k hk => by have := no_short_return g hg e he hk; omega)
    rw [h1, h2]; simp
  · have : dpot E star g (.inc e .right .plus) ≤ dpot E star g (.inc e .left .plus) :=
      dpot_le fun k hk => le_dpot (Reach.plusT e k hk)
    have : (dpot E star g (.inc e .right .plus) : ℝ) ≤ dpot E star g (.inc e .left .plus) := by
      exact_mod_cast this
    linarith

lemma arc_tL (e f : Edge E) (hne : e ≠ f) (heq : e.1.1 = f.1.1) :
    (dpot E star g (.inc f .left .plus) : ℝ) - dpot E star g (.inc e .left .minus) ≤
      cost g star (.inc e .left .minus) (.inc f .left .plus) := by
  simp only [cost]
  have : dpot E star g (.inc f .left .plus) ≤ dpot E star g (.inc e .left .minus) :=
    dpot_le fun k hk => le_dpot (Reach.transL e f k hne heq hk)
  have : (dpot E star g (.inc f .left .plus) : ℝ) ≤ dpot E star g (.inc e .left .minus) := by
    exact_mod_cast this
  linarith

lemma arc_tR (e f : Edge E) (hne : e ≠ f) (heq : e.1.2 = f.1.2) :
    (dpot E star g (.inc e .right .minus) : ℝ) - dpot E star g (.inc f .right .plus) ≤
      cost g star (.inc f .right .plus) (.inc e .right .minus) := by
  simp only [cost]
  have : dpot E star g (.inc e .right .minus) ≤ dpot E star g (.inc f .right .plus) :=
    dpot_le fun k hk => le_dpot (Reach.transR e f k hne heq hk)
  have : (dpot E star g (.inc e .right .minus) : ℝ) ≤ dpot E star g (.inc f .right .plus) := by
    exact_mod_cast this
  linarith

lemma arc_minus (e : Edge E) :
    (dpot E star g (.inc e .left .minus) : ℝ) - dpot E star g (.inc e .right .minus) ≤
      cost g star (.inc e .right .minus) (.inc e .left .minus) := by
  simp only [cost]
  have : dpot E star g (.inc e .left .minus) ≤ dpot E star g (.inc e .right .minus) + 2 :=
    dpot_le fun k hk => by
      have := le_dpot (g := g) (Reach.minusT e k hk)
      omega
  have : (dpot E star g (.inc e .left .minus) : ℝ) ≤ dpot E star g (.inc e .right .minus) + 2 := by
    exact_mod_cast this
  linarith

attribute [local irreducible] dpot cost in
lemma arc_ineq (hg4 : 4 ≤ g) (hg : (g : ℕ∞) ≤ (toGraph E).egirth) (x y : AuxNode E)
    (h : auxArc x y) :
    (dpot E star g y : ℝ) - dpot E star g x ≤ cost g star x y := by
  rcases x with _ | _ | ⟨e, s, σ⟩ <;> rcases y with _ | _ | ⟨f, t, τ⟩ <;>
    (try cases s) <;> (try cases σ) <;> (try cases t) <;> (try cases τ) <;>
    simp only [auxArc] at h <;>
    first
    | exact arc_src hg4 _
    | exact arc_snk _
    | exact arc_tL _ _ h.1 h.2
    | exact arc_tR _ _ h.1 h.2
    | (subst h; exact arc_plus hg _)
    | (subst h; exact arc_minus _)


omit [Fintype L] [Fintype R] in
lemma sum_side (F : Side → ℝ) : ∑ s : Side, F s = F .left + F .right := by
  have : (Finset.univ : Finset Side) = {.left, .right} := by ext x; cases x <;> simp
  rw [this, Finset.sum_pair (by decide)]

omit [Fintype L] [Fintype R] in
lemma sum_sgn (F : Sgn → ℝ) : ∑ s : Sgn, F s = F .plus + F .minus := by
  have : (Finset.univ : Finset Sgn) = {.plus, .minus} := by ext x; cases x <;> simp
  rw [this, Finset.sum_pair (by decide)]

lemma sum_aux (F : AuxNode E → ℝ) : ∑ x, F x = F .src + F .snk + ∑ e : Edge E,
    (F (.inc e .left .plus) + F (.inc e .left .minus) + F (.inc e .right .plus) +
      F (.inc e .right .minus)) := by
  let eqv : Option (Option (Edge E × Side × Sgn)) ≃ AuxNode E :=
    { toFun := fun x => match x with
        | none => .src
        | some none => .snk
        | some (some (e, s, σ)) => .inc e s σ
      invFun := fun n => match n with
        | .src => none
        | .snk => some none
        | .inc e s σ => some (some (e, s, σ))
      left_inv := fun x => by rcases x with _ | _ | ⟨e, s, σ⟩ <;> rfl
      right_inv := fun n => by cases n <;> rfl }
  rw [← Equiv.sum_comp eqv]
  simp only [Fintype.sum_option, Fintype.sum_prod_type, sum_side, sum_sgn, eqv, Equiv.coe_fn_mk]
  simp only [add_assoc]

lemma vw_eq (J : Edge E → ℝ) (v : L ⊕ R) :
    vertexWeight J v = ∑ e : Edge E, if Inc v e.1 then J e else 0 := by
  unfold vertexWeight
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) (fun e : Edge E => J e)).symm

lemma vw_total (J : Edge E → ℝ) : ∑ v : L ⊕ R, vertexWeight J v = 2 * ∑ e : Edge E, J e := by
  simp only [vw_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_sum_type]
  rw [Finset.sum_eq_single e.1.1
      (fun b _ hb => if_neg (fun h : Inc (Sum.inl b) e.1 => hb h.symm)) (by simp),
    Finset.sum_eq_single e.1.2
      (fun b _ hb => if_neg (fun h : Inc (Sum.inr b) e.1 => hb h.symm)) (by simp)]
  rw [if_pos (show Inc (Sum.inl e.1.1) e.1 from rfl), if_pos (show Inc (Sum.inr e.1.2) e.1 from rfl)]
  ring

lemma slack_sum (Jp Jm : Edge E → ℝ) (α : L ⊕ R → Edge E → Edge E → ℝ) (v : L ⊕ R)
    (hα : SatisfiesCoeffCond Jp Jm v (α v)) :
    ∑ e : Edge E, (if Inc v e.1 then slack Jp α v e else 0) =
      vertexWeight Jp v - vertexWeight Jm v := by
  have key : ∑ e : Edge E, (if Inc v e.1 then ∑ f with Inc v f.1 ∧ f ≠ e, α v f e else 0) =
      ∑ e : Edge E, (if Inc v e.1 then Jm e else 0) := by
    have h1 : ∀ e : Edge E, (if Inc v e.1 then ∑ f with Inc v f.1 ∧ f ≠ e, α v f e else 0) =
        ∑ f : Edge E, if Inc v e.1 ∧ Inc v f.1 ∧ f ≠ e then α v f e else 0 := by
      intro e
      split_ifs with he
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ => ?_
        simp [he]
      · simp [he]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rw [← hα.2.1 f hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases eq_or_ne e f with rfl | hfe
      · simp
      · by_cases he : Inc v e.1 <;> simp [he, hf, hfe, hfe.symm]
    · refine Finset.sum_eq_zero fun e _ => ?_
      simp [hf]
  rw [vw_eq, vw_eq, ← key, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [slack]

end Net

end GBx_P46

open GirthBethe.Sharp

open scoped Classical in
theorem solution {L R : Type*} [Fintype L] [Fintype R]
    (E : Finset (L × R))
    (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g) (hgirth : (g : ℕ∞) ≤ (toGraph E).egirth)
    (Jp Jm : Edge E → ℝ) (hp : ∀ e, 0 ≤ Jp e) (hm : ∀ e, 0 ≤ Jm e)
    (htotal : ∀ v, vertexWeight Jm v ≤ vertexWeight Jp v)
    (hoff : ∀ v, ∀ e : Edge E, Inc v e.1 →
      Jm e ≤ ∑ f with Inc v f.1 ∧ f ≠ e, Jp f) (star : L) :
    (g : ℝ) * vertexWeight Jp (Sum.inl star) ≤
      (∑ v : L ⊕ R, vertexWeight Jm v) +
        (((g : ℝ) - 2) / 2) * (∑ v : L ⊕ R, (vertexWeight Jp v - vertexWeight Jm v)) +
        2 * (vertexWeight Jp (Sum.inl star) - vertexWeight Jm (Sum.inl star)) := by
  choose α hα using fun v => local_transfer_coefficients E Jp Jm hp hm v (htotal v) (hoff v)
  obtain ⟨hflow, hval, hhalf⟩ := auxiliary_flow_value E Jp Jm hp hm α hα
  set φ := auxFlow Jp Jm α with hφ
  set D : AuxNode E → ℝ := fun x => (GBx_P46.dpot E star g x : ℝ) with hD
  have htel : ∑ x, ∑ y, φ x y * (D y - D x) = 0 := by
    have e1 : ∑ x, ∑ y, φ x y * D y = ∑ x, D x * ∑ y, φ y x := by
      rw [Finset.sum_comm]; simp [Finset.mul_sum, mul_comm]
    have e2 : ∑ x, ∑ y, φ x y * D x = ∑ x, D x * ∑ y, φ x y := by
      simp [Finset.mul_sum, mul_comm]
    rw [show (∑ x, ∑ y, φ x y * (D y - D x)) = ∑ x, ∑ y, φ x y * D y - ∑ x, ∑ y, φ x y * D x by
      simp only [mul_sub, Finset.sum_sub_distrib], e1, e2, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← mul_sub]
    by_cases hs : x = AuxNode.src
    · subst hs; simp [hD, GBx_P46.dpot_src]
    by_cases ht : x = AuxNode.snk
    · subst ht; simp [hD, GBx_P46.dpot_snk]
    rw [hflow.2.2 x hs ht, sub_self, mul_zero]
  have hle : ∑ x, ∑ y, φ x y * (D y - D x) ≤ ∑ x, ∑ y, φ x y * GBx_P46.cost g star x y := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases ha : auxArc x y
    · exact mul_le_mul_of_nonneg_left (GBx_P46.arc_ineq hg4 hgirth x y ha) (hflow.2.1 x y ha)
    · rw [hflow.1 x y ha]; simp
  have hcost : ∑ x, ∑ y, φ x y * GBx_P46.cost g star x y =
      ∑ e : Edge E, ((if e.1.1 = star then -(g : ℝ) else 0) * Jp e + 2 * Jm e +
        slack Jp α (Sum.inl e.1.1) e * (((g : ℝ) - 2) + if e.1.1 = star then 2 else 0)) := by
    rw [GBx_P46.sum_aux]
    simp only [GBx_P46.sum_aux]
    simp only [hφ, auxFlow, GBx_P46.cost, mul_zero, zero_mul, add_zero, zero_add,
      Finset.sum_const_zero]
    have hs : ∀ (x : Edge E) (c d : ℝ) (inst : DecidablePred (fun y => x = y)),
        (∑ y : Edge E, (@ite _ (x = y) (inst y) c 0) * d) = c * d := by
      intro x c d inst
      rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul]) (by simp)]
      simp
    simp only [hs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hsrc : ∑ e : Edge E, slack Jp α (Sum.inl e.1.1) e = ∑ e, (Jp e - Jm e) := by
    rw [← hval]; unfold flowValue
    rw [GBx_P46.sum_aux, GBx_P46.sum_aux]
    simp [auxNetwork, hφ, auxFlow]
  have hstar : ∑ e : Edge E, (if e.1.1 = star then slack Jp α (Sum.inl e.1.1) e else 0) =
      vertexWeight Jp (Sum.inl star) - vertexWeight Jm (Sum.inl star) := by
    rw [← GBx_P46.slack_sum Jp Jm α (Sum.inl star) (hα _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.1.1 = star
    · rw [if_pos h, if_pos (show Inc (Sum.inl star) e.1 from h), h]
    · rw [if_neg h, if_neg (show ¬ Inc (Sum.inl star) e.1 from h)]
  have hJp : ∑ e : Edge E, (if e.1.1 = star then -(g : ℝ) else 0) * Jp e =
      -(g : ℝ) * vertexWeight Jp (Sum.inl star) := by
    rw [GBx_P46.vw_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.1.1 = star
    · rw [if_pos h, if_pos (show Inc (Sum.inl star) e.1 from h)]
    · rw [if_neg h, if_neg (show ¬ Inc (Sum.inl star) e.1 from h)]; ring
  have hsplit : ∑ e : Edge E, ((if e.1.1 = star then -(g : ℝ) else 0) * Jp e + 2 * Jm e +
        slack Jp α (Sum.inl e.1.1) e * (((g : ℝ) - 2) + if e.1.1 = star then 2 else 0)) =
      (∑ e : Edge E, (if e.1.1 = star then -(g : ℝ) else 0) * Jp e) + 2 * ∑ e : Edge E, Jm e +
        ((g : ℝ) - 2) * ∑ e : Edge E, slack Jp α (Sum.inl e.1.1) e +
        2 * ∑ e : Edge E, (if e.1.1 = star then slack Jp α (Sum.inl e.1.1) e else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  have hJm := GBx_P46.vw_total Jm
  have h0 : 0 ≤ ∑ x, ∑ y, φ x y * GBx_P46.cost g star x y := htel ▸ hle
  rw [hcost, hsplit, hJp, hstar, hsrc] at h0
  have hh : ((g : ℝ) - 2) * ∑ e : Edge E, (Jp e - Jm e) =
      ((g : ℝ) - 2) / 2 * ∑ v : L ⊕ R, (vertexWeight Jp v - vertexWeight Jm v) := by
    rw [hhalf]; ring
  linarith
