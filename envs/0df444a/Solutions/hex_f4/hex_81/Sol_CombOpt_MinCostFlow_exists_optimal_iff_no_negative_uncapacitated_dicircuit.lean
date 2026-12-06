-- Prove2me | solution 1 for CombOpt.MinCostFlow.exists_optimal_iff_no_negative_uncapacitated_dicircuit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:30.639161+00:00
-- url     : https://prove2.me/submissions/332c86a2-a251-4b7b-8887-e909976d1076

import Definitions.hex_7d.hex_95.Def_CombOpt_MinCostFlow_Digraph_reducedCost
import Mathlib
import Definitions.hex_58.hex_cf.Def_CombOpt_MinCostFlow_Digraph_IsOptimalFlow
import Definitions.hex_23.hex_b8.Def_CombOpt_MinCostFlow_Digraph_Circuit_cost
import Definitions.hex_da.hex_fa.Def_CombOpt_MinCostFlow_Digraph_Circuit_IsDicircuit
import Theorems.hex_be.hex_78.Thm_CombOpt_MinCostFlow_optimal_iff_no_negative_incrementing_circuit
import Theorems.hex_3b.hex_4e.Thm_CombOpt_ShortestPath_theorem_2_12
import Theorems.hex_39.hex_d4.Thm_LinearOptimization_polyhedron_linear_image
import Theorems.hex_00.hex_c9.Thm_LinearOptimization_polyhedron_closed
open CombOpt
private lemma path_nodes {V D : Type*} (H : ShortestPath.Digraph V D) {a b} {p : List D} (walk : H.IsDipath a p b) : a :: p.map H.head = p.map H.tail ++ [b] := by
  induction walk with
  | nil => rfl
  | cons e p he _ ih => simpa [he] using congrArg (List.cons (H.tail e)) ih

private lemma indexed_walk {V D : Type*} (H : ShortestPath.Digraph V D) {a} {p : List D} (walk : H.IsDicircuit a p) :
    ∃ v : Fin (p.length+1) → V, v 0 = v (Fin.last _) ∧ Function.Injective (fun i : Fin p.length => v i.castSucc) ∧
    ∀ i : Fin p.length, H.tail (p.get i) = v i.castSucc ∧ H.head (p.get i) = v i.succ := by
  have eq := path_nodes H walk.1
  let v (i : Fin (p.length+1)) := (p.map H.tail ++ [a])[i.val]'(by simp; omega)
  have first (i : Fin p.length) : v i.castSucc = H.tail (p.get i) := by simp [v,List.getElem_append_left,i.isLt,List.get_eq_getElem]
  have alt (i : Fin (p.length+1)) : v i = (a::p.map H.head)[i.val]'(by simp; omega) := by simp only [v,eq]
  refine ⟨v,?_,?_,fun i => ⟨(first i).symm,?_⟩⟩
  · rw [alt]; simp [v,List.getElem_append_right]
  · intro i j he; change v i.castSucc = v j.castSucc at he; rw [first,first] at he; apply Fin.ext; let u : Fin (p.map H.tail).length := ⟨i.val,by simpa using i.isLt⟩; let w : Fin (p.map H.tail).length := ⟨j.val,by simpa using j.isLt⟩; have eq : u = w := (List.nodup_iff_injective_getElem.mp walk.2.2.2) (by simpa [u,w,List.get_eq_getElem] using he); exact congrArg (fun t : Fin (p.map H.tail).length => t.val) eq
  · rw [alt]; simp [List.get_eq_getElem]

private def cyclicNext {n : ℕ} (i : Fin n) : Fin n := if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
private lemma next_node {V : Type*} {n : ℕ} (v : Fin (n+1) → V) (cl : v 0 = v (Fin.last n)) (i : Fin n) : v (cyclicNext i).castSucc = v i.succ := by
  unfold cyclicNext; split_ifs with h
  · rfl
  · change v 0 = v i.succ; rw [cl]; congr 1; apply Fin.ext; simp; omega

private lemma flip_indices {n : ℕ} {i j : Fin n} (hij : cyclicNext i = j) (hji : cyclicNext j = i) : n ≤ 2 := by
  have h1 := congrArg Fin.val hij; have h2 := congrArg Fin.val hji; unfold cyclicNext at h1 h2; split_ifs at * <;> simp only at * <;> omega

private abbrev ArcSet {E : Type*} (allowed : E → Bool → Prop) := {q : E × Bool // allowed q.1 q.2}
private def oriented {V E : Type*} (G : MinCostFlow.Digraph V E) (allowed : E → Bool → Prop) : ShortestPath.Digraph V (ArcSet allowed) :=
  ⟨fun e => if e.val.2 then G.tail e.val.1 else G.head e.val.1,fun e => if e.val.2 then G.head e.val.1 else G.tail e.val.1⟩
private def signedCost {E : Type*} {allowed : E → Bool → Prop} (c : E → ℝ) (e : ArcSet allowed) := if e.val.2 then c e.val.1 else -c e.val.1

private lemma lift_negative {V E : Type*} (G : MinCostFlow.Digraph V E) (allowed : E → Bool → Prop) (c : E → ℝ)
    (neg : (oriented G allowed).HasNegativeDicircuit (signedCost c)) : ∃ C : G.Circuit, (∀ i, allowed (C.arc i) (C.forward i)) ∧ C.cost c < 0 := by
  classical
  obtain ⟨a,p,hp,neg⟩ := neg
  obtain ⟨v,cl,inj,inc⟩ := indexed_walk _ hp
  let arc (i : Fin p.length) := (p.get i).val.1
  let flag (i : Fin p.length) := (p.get i).val.2
  let val (i : Fin p.length) := signedCost c (p.get i)
  have total : ∑ i, val i < 0 := by
    convert neg using 1; change (∑ i, signedCost c (p.get i)) = (p.map (signedCost c)).sum
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [List.get_eq_getElem]
  have arcs : Function.Injective arc := by
    intro i j eq; by_contra ne
    have opp : flag i ≠ flag j := by
      intro ff; apply ne; apply Fin.ext; have eq' : p.get i = p.get j := Subtype.ext (Prod.ext eq ff)
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp.2.2.1) (by simpa [List.get_eq_getElem] using eq'))
    have swapped {s t : Fin p.length} (e : arc s = arc t) (f : flag s ≠ flag t) : cyclicNext s = t := by
      apply inj; change v (cyclicNext s).castSucc = v t.castSucc; rw [next_node v cl,← (inc s).2,← (inc t).1]
      change (if flag s then G.head (arc s) else G.tail (arc s)) = (if flag t then G.tail (arc t) else G.head (arc t)); rw [e]; cases hs : flag s <;> cases ht : flag t <;> simp_all
    have bound := flip_indices (swapped eq opp) (swapped eq.symm (Ne.symm opp))
    have eqv : val i + val j = 0 := by change (if flag i then c (arc i) else -c (arc i)) + (if flag j then c (arc j) else -c (arc j)) = 0; rw [eq]; cases hi : flag i <;> cases hj : flag j <;> simp_all
    have cover : ({i,j} : Finset (Fin p.length)) = Finset.univ := by apply Finset.eq_univ_of_card; have different : i.val ≠ j.val := fun he => ne (Fin.ext he); simpa [ne] using (show 2 = p.length by omega)
    rw [← cover,Finset.sum_pair ne,eqv] at total; exact (lt_irrefl _ total)
  let C : G.Circuit := {length := p.length, one_le_length := List.length_pos_iff.mpr hp.2.1, node := v, arc := arc,forward := flag,closed := cl,arc_injective := arcs,
                         node_injective := by intro i j hi hj hh; exact congrArg Fin.castSucc (inj (a₁ := ⟨i.val,hi⟩) (a₂ := ⟨j.val,hj⟩) hh),
                         incident := by intro i; have h := inc i; change ((if flag i then G.tail (arc i) else G.head (arc i)) = _ ∧ (if flag i then G.head (arc i) else G.tail (arc i)) = _) at h; cases hf : flag i <;> simp_all}
  exact ⟨C,fun i => (p.get i).property,total⟩

open scoped Matrix
private lemma cost_closed {I E : Type*} [Fintype I] [Fintype E] (A : I → E → ℝ) (b : I → ℝ) (c : E → ℝ)
    (image_closed : ∀ (B : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card E)) ℝ) d (M : Matrix (Fin 1) (Fin (Fintype.card E)) ℝ), IsClosed (M.mulVec '' LinearOptimization.polyhedron B d)) :
    IsClosed {t : ℝ | ∃ x, (∀ i, A i ⬝ᵥ x ≤ b i) ∧ c ⬝ᵥ x = t} := by
  classical
  let f := Fintype.equivFin I; let g := Fintype.equivFin E
  let B : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card E)) ℝ := fun i j => -A (f.symm i) (g.symm j)
  let d := fun i => -b (f.symm i)
  let M : Matrix (Fin 1) (Fin (Fintype.card E)) ℝ := fun _ j => c (g.symm j)
  have sum (v : E → ℝ) (z : Fin (Fintype.card E) → ℝ) : (∑ j, v (g.symm j) * z j) = v ⬝ᵥ (fun e => z (g e)) := by simpa [dotProduct] using (g.sum_comp (fun j => v (g.symm j)*z j)).symm
  have mem (z) : z ∈ LinearOptimization.polyhedron B d ↔ ∀ i, A i ⬝ᵥ (fun e => z (g e)) ≤ b i := by
    change (∀ i, -b (f.symm i) ≤ ∑ j, (-A (f.symm i) (g.symm j))*z j) ↔ _
    simp only [neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff,sum]; constructor <;> intro h i; simpa using h (f i); exact h (f.symm i)
  have eq : {t : ℝ | ∃ x, (∀ i, A i ⬝ᵥ x ≤ b i) ∧ c ⬝ᵥ x = t} = (fun t : ℝ => fun _ : Fin 1 => t) ⁻¹' (M.mulVec '' LinearOptimization.polyhedron B d) := by
    ext t; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨fun j => x (g.symm j),(mem _).mpr (by simpa using hx),by funext k; change ∑ j, c (g.symm j)*x (g.symm j) = _; rw [sum]; simp⟩
    · rintro ⟨z,hz,he⟩; exact ⟨fun e => z (g e),(mem z).mp hz,(sum c z).symm.trans (congrFun he 0)⟩
  rw [eq]; exact (image_closed B d M).preimage (continuous_pi fun _ => continuous_id)

open CombOpt.MinCostFlow
open scoped Matrix
private def incidence {V E : Type*} [DecidableEq V] (G : Digraph V E) (v : V) (e : E) : ℝ := (if G.head e = v then 1 else 0) - (if G.tail e = v then 1 else 0)
private lemma inc_dot {V E : Type*} [DecidableEq V] [Fintype E] (G : Digraph V E) (v : V) (x : E → ℝ) : incidence G v ⬝ᵥ x = G.netInflow x v := by
  classical
  simp [incidence,dotProduct,Digraph.netInflow,sub_mul,Finset.sum_sub_distrib,Finset.sum_filter,ite_mul]
private lemma sum_inc {V E : Type*} [DecidableEq V] [Fintype V] (G : Digraph V E) (e : E) (y : V → ℝ) :
    ∑ v, y v * incidence G v e = y (G.head e) - y (G.tail e) := by
  classical
  simp [incidence,mul_sub,Finset.sum_sub_distrib,mul_ite]

private lemma feasible_cost_closed {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : MinCostFlow.Digraph V E) (b : V → ℝ) (u : E → EReal) (c : E → ℝ) (hu : ∀ e, 0 ≤ u e)
    (image_closed : ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) d (M : Matrix (Fin 1) (Fin n) ℝ), IsClosed (M.mulVec '' LinearOptimization.polyhedron B d)) : IsClosed {t : ℝ | ∃ x, G.IsFeasibleFlow b u x ∧ c ⬝ᵥ x = t} := by
  classical
  let K := {e : E // u e ≠ ⊤}; let I := (V ⊕ V) ⊕ (E ⊕ K)
  let A : I → E → ℝ := Sum.elim (Sum.elim (incidence G) (fun v => -(incidence G v))) (Sum.elim (fun e => -Pi.single e 1) (fun k => Pi.single k.val 1))
  let d : I → ℝ := Sum.elim (Sum.elim b (-b)) (Sum.elim (fun _ => 0) (fun k => (u k.val).toReal))
  have cast (k : K) : ((u k.val).toReal : EReal) = u k.val := EReal.coe_toReal k.property ((EReal.bot_lt_zero.trans_le (hu k.val)).ne')
  have feas (z) : (∀ i, A i ⬝ᵥ z ≤ d i) ↔ G.IsFeasibleFlow b u z := by
    constructor
    · intro h; refine ⟨fun v => le_antisymm ?_ ?_,fun e => ⟨?_,?_⟩⟩
      · simpa [A,d,inc_dot] using h (.inl (.inl v))
      · simpa [A,d,neg_dotProduct,inc_dot] using h (.inl (.inr v))
      · simpa [A,d,neg_dotProduct] using h (.inr (.inl e))
      · by_cases ht : u e = ⊤
        · simp [ht]
        · rw [← cast ⟨e,ht⟩,EReal.coe_le_coe_iff]; simpa [A,d] using h (.inr (.inr ⟨e,ht⟩))
    · intro h i; rcases i with (v|v)|(e|k)
      · simpa [A,d,inc_dot,h.1]
      · simp [A,d,neg_dotProduct,inc_dot,h.1]
      · simpa [A,d,neg_dotProduct] using (h.2 e).1
      · simpa [A,d] using EReal.coe_le_coe_iff.mp ((h.2 k.val).2.trans_eq (cast k).symm)
  simpa only [feas] using cost_closed A d c image_closed

namespace CycleOptimization
open CombOpt.MinCostFlow
private def infiniteForward {E : Type*} (u : E → EReal) (e : E) (f : Bool) := f = true ∧ u e = ⊤
private lemma flow_attains {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : MinCostFlow.Digraph V E) (b : V → ℝ) (u : E → EReal) (c : E → ℝ)
    (hu : ∀ e, 0 ≤ u e) (hf : ∃ x, G.IsFeasibleFlow b u x) (y : V → ℝ) (potential : ∀ e, u e = ⊤ → 0 ≤ G.reducedCost c y e)
    (closed : IsClosed {t : ℝ | ∃ x, G.IsFeasibleFlow b u x ∧ c ⬝ᵥ x = t}) : ∃ x, G.IsOptimalFlow b u c x := by
  classical
  let L (e : E) := min 0 (G.reducedCost c y e) * (u e).toReal
  have bound (x) (hx : G.IsFeasibleFlow b u x) (e) : L e ≤ G.reducedCost c y e * x e := by
    by_cases cap : u e = ⊤
    · simpa [L,cap] using mul_nonneg (potential e cap) (hx.2 e).1
    · have cast := EReal.coe_toReal cap (EReal.bot_lt_zero.trans_le (hu e)).ne'
      have ub := EReal.coe_le_coe_iff.mp ((hx.2 e).2.trans_eq cast.symm)
      exact (mul_le_mul_of_nonpos_left ub (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hx.2 e).1)
  have bal (x) (hx : G.IsFeasibleFlow b u x) : ∑ v, b v*y v = ∑ e, (y (G.head e)-y (G.tail e))*x e := by
    calc _ = ∑ v, (incidence G v ⬝ᵥ x)*y v := by simp only [inc_dot,hx.1]
         _ = ∑ e, (∑ v, y v * incidence G v e)*x e := by simp only [dotProduct,Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; apply Finset.sum_congr rfl; intro v _; ring
         _ = _ := by simp only [sum_inc]
  let S := {t : ℝ | ∃ x, G.IsFeasibleFlow b u x ∧ c ⬝ᵥ x = t}
  have bb : BddBelow S := by
    refine ⟨(∑ e, L e) + ∑ v, b v*y v,?_⟩; rintro _ ⟨x,hx,rfl⟩; rw [bal x hx,← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro e _; have h := bound x hx e; unfold Digraph.reducedCost at h; linarith only [h,show (c e + y (G.tail e) - y (G.head e))*x e + (y (G.head e)-y (G.tail e))*x e = c e*x e by ring]
  obtain ⟨x,hx⟩ := hf; have least := closed.isLeast_csInf (show S.Nonempty from ⟨_,x,hx,rfl⟩) bb
  obtain ⟨z,hz,eq⟩ := least.1; refine ⟨z,hz,fun w hw => ?_⟩; change c ⬝ᵥ z ≤ c ⬝ᵥ w; rw [eq]; exact least.2 ⟨w,hw,rfl⟩
end CycleOptimization

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : CombOpt.MinCostFlow.Digraph V E) (b : V → ℝ) (u : E → EReal) (c : E → ℝ)
    (hb : ∑ v, b v = 0) (hu : ∀ e, 0 ≤ u e)
    (hfeas : ∃ x, G.IsFeasibleFlow b u x) :
    (∃ x, G.IsOptimalFlow b u c x) ↔
      ¬∃ C : G.Circuit, C.IsDicircuit ∧ (∀ i, u (C.arc i) = ⊤) ∧ C.cost c < 0 := by
  classical
  constructor
  · rintro ⟨x,opt⟩ ⟨C,forward,inf,neg⟩
    apply (CombOpt.MinCostFlow.optimal_iff_no_negative_incrementing_circuit G b u c hb hu x opt.1).mp opt
    refine ⟨C,fun i => ⟨fun _ => ?_,fun h => ?_⟩,neg⟩
    · rw [inf]; exact EReal.coe_lt_top _
    · simp [forward i] at h
  · intro no
    let allow := CycleOptimization.infiniteForward u
    have nonneg : ¬ (oriented G allow).HasNegativeDicircuit (signedCost c) := by
      intro h; obtain ⟨C,ok,neg⟩ := lift_negative G allow c h; exact no ⟨C,fun i => (ok i).1,fun i => (ok i).2,neg⟩
    obtain ⟨y,hy⟩ := (CombOpt.ShortestPath.theorem_2_12 (oriented G allow) (signedCost c)).mpr nonneg
    apply CycleOptimization.flow_attains G b u c hu hfeas y _ (feasible_cost_closed G b u c hu ?_)
    · intro e he; have h := hy (⟨(e,true),rfl,he⟩ : ArcSet allow); change y (G.head e) ≤ y (G.tail e) + c e at h; unfold CombOpt.MinCostFlow.Digraph.reducedCost; linarith
    · intro m n B d M
      obtain ⟨m',A',b',eq⟩ := LinearOptimization.polyhedron_linear_image B d M
      rw [eq]; exact LinearOptimization.polyhedron_closed A' b'
