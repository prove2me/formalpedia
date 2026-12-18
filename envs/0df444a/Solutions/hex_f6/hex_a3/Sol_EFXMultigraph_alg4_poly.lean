-- Prove2me | solution 1 for EFXMultigraph.alg4_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:45:58.425042+00:00
-- url     : https://prove2.me/submissions/bb94856e-d209-4072-b710-fae474165404

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_8d.hex_97.Thm_EFXMultigraph_reduceTrees_poly
import Theorems.hex_6f.hex_60.Thm_EFXMultigraph_reduceTrees_progress_simple
import Theorems.hex_98.hex_7a.Thm_EFXMultigraph_lemma_2_14
import Theorems.hex_1e.hex_9b.Thm_EFXMultigraph_lemma_4_4
import Theorems.hex_0a.hex_b5.Thm_EFXMultigraph_lemma_4_5

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PROGA4

open EFXMultigraph

variable {n m : ℕ}

/-! ### Valuation-parametric resentment and the table of queried values -/

def Rs (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (u x : Fin n) : Prop :=
  u ≠ x ∧ w u (X u) < w u (a u x)

def IsResR (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (x : Fin n) : Prop := ∃ u, Rs a w X u x

def TreeHR (a : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m)
    (r : Fin n) : Prop :=
  ∃ x y z, Relation.ReflTransGen (Rs a w X) r x ∧ Rs a w X x y ∧ Rs a w X y z

def resL (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap fun u => (u, X u) :: (List.finRange n).map fun x => (u, a u x)

lemma resL_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (resL a X).length = n * (1 + n) := by
  simp only [resL, List.length_flatMap, List.length_cons, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

section Agree

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

local notation "W" => OracleProg.restrictTo (resL U.a X) I.v

lemma resents_eq : Resents U X = Rs U.a W X := by
  funext u x
  have h1 : W u (X u) = I.v u (X u) := OracleProg.restrictTo_of_mem (by
    simp only [resL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
    exact ⟨u, Or.inl rfl⟩)
  have h2 : W u (U.a u x) = I.v u (U.a u x) := OracleProg.restrictTo_of_mem (by
    simp only [resL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_map]
    exact ⟨u, Or.inr ⟨x, rfl⟩⟩)
  simp only [Resents, Rs, h1, h2]

lemma treeH_iff (r : Fin n) : TreeHeightGtOne U X r ↔ TreeHR U.a W X r := by
  unfold TreeHeightGtOne TreeHR InTreeOf; rw [resents_eq]

lemma isRes_iff (r : Fin n) : IsResented U X r ↔ IsResR U.a W X r := by
  unfold IsResented IsResR; rw [resents_eq]

end Agree

/-! ### Greedy orientation -/

noncomputable def greedyAux
    (C : Alloc n m → Fin n → OracleProg n m (Finset (Fin m))) : ℕ → OracleProg n m (Alloc n m)
  | 0 => OracleProg.ret (fun _ => ∅)
  | t + 1 => OracleProg.bind (greedyAux C t) fun X =>
      if h : t < n then OracleProg.bind (C X ⟨t, h⟩) (fun B => OracleProg.ret (Function.update X ⟨t, h⟩ B))
      else OracleProg.ret X

lemma greedyAux_eval (C : Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
    (v : Fin n → Finset (Fin m) → ℝ) (t : ℕ) :
    (greedyAux C (t + 1)).eval v =
      if h : t < n then Function.update ((greedyAux C t).eval v) ⟨t, h⟩
        ((C ((greedyAux C t).eval v) ⟨t, h⟩).eval v)
      else (greedyAux C t).eval v := by
  simp only [greedyAux, OracleProg.eval_bind]
  split_ifs <;> simp

lemma greedyAux_queries (C : Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
    (v : Fin n → Finset (Fin m) → ℝ) (c : ℕ) (hc : ∀ X i, (C X i).queries v ≤ c) (t : ℕ) :
    (greedyAux C t).queries v ≤ t * c := by
  induction t with
  | zero => simp [greedyAux]
  | succ t ih =>
    simp only [greedyAux, OracleProg.queries_bind]
    split_ifs
    · simp only [OracleProg.queries_bind, OracleProg.queries_ret, add_zero]
      have := hc ((greedyAux C t).eval v) ⟨t, by assumption⟩
      nlinarith
    · simp only [OracleProg.queries_ret, add_zero]; nlinarith

/-! ### Remove Trees -/

noncomputable def a4Step (a : Fin n → Fin n → Finset (Fin m))
    (RT : Alloc n m → Fin n → OracleProg n m (Alloc n m)) (X : Alloc n m) :
    OracleProg n m (Option (Alloc n m)) :=
  OracleProg.bind (OracleProg.ask (resL a X)) fun w =>
    if h : ∃ r, ¬ IsResR a w X r ∧ TreeHR a w X r then
      OracleProg.bind (RT X (Classical.choose h)) (fun X' => OracleProg.ret (some X'))
    else OracleProg.ret none

lemma prefix_of_rtg {I : MultigraphInstance n m} (U : UnitBundles I) (X0 X : Alloc n m)
    (h : Relation.ReflTransGen (fun Y Y' => ∃ r c, ¬ IsResented U Y r ∧ TreeHeightGtOne U Y r ∧
      ReduceTreesRun U Y r Y' c) X0 X) :
    ∃ len Xs calls, Alg4Prefix U X0 len Xs calls ∧ Xs len = X := by
  induction h with
  | refl => exact ⟨0, fun _ => X0, fun _ => 0, ⟨rfl, fun s hs => absurd hs (by omega)⟩, rfl⟩
  | tail _ hR ih =>
    rename_i y z _
    obtain ⟨len, Xs, calls, ⟨h0, hst⟩, hlen⟩ := ih
    obtain ⟨r, c, hr1, hr2, hr3⟩ := hR
    refine ⟨len + 1, fun i => if i ≤ len then Xs i else z, fun i => if i < len then calls i else c,
      ⟨by simp [h0], fun s hs => ?_⟩, by simp⟩
    by_cases hsl : s < len
    · obtain ⟨r', hr'⟩ := hst s hsl
      refine ⟨r', ?_⟩
      simpa [hsl.le, show s + 1 ≤ len from hsl, hsl] using hr'
    · have : s = len := by omega
      subst this
      refine ⟨r, ?_⟩
      simp only [le_refl, if_true, show ¬ s + 1 ≤ s by omega, if_false, lt_irrefl]
      rw [hlen]; exact ⟨hr1, hr2, hr3⟩

end EFXMultigraph.PROGA4

open EFXMultigraph EFXMultigraph.PROGA4 in
theorem solution :
    ∃ (A : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → OracleProg n m (Alloc n m))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I), I.Cancelable →
        IsSimpleHeightOne U ((A n m I.graph U.a U.b).eval I.v) ∧
          (A n m I.graph U.a U.b).queries I.v ≤ p.eval (n + m) := by
  obtain ⟨C, pC, hC⟩ := choose_poly
  obtain ⟨RT, pR, hRT⟩ := reduceTrees_poly
  obtain ⟨p4, h45⟩ := lemma_4_5
  refine ⟨fun n m Γ a b =>
      OracleProg.bind (greedyAux (fun X i => C n m Γ a b X i) n) fun X0 =>
        OracleProg.loop (a4Step a (fun X r => RT n m Γ a b X r)) (p4.eval n + 1) X0,
    Polynomial.X * pC + (p4 + 1) * (Polynomial.X * (1 + Polynomial.X) + pR), ?_⟩
  intro n m I U hI
  -- the greedy stage
  set G := greedyAux (fun X i => C n m I.graph U.a U.b X i) n with hG
  have hgreedy : IsGreedyOutput U (G.eval I.v) := by
    refine ⟨fun t => (greedyAux (fun X i => C n m I.graph U.a U.b X i) t).eval I.v,
      ⟨rfl, fun t ht => ?_⟩, rfl⟩
    refine ⟨_, (hC n m I U _ ⟨t, ht⟩).1, ?_⟩
    dsimp only; rw [greedyAux_eval]; simp [ht]
  have hX0 : IsSimple U (G.eval I.v) := (lemma_2_14 I hI U).2 _ hgreedy
  obtain ⟨hex4, hbd4, hout4⟩ := h45 n m I hI U (G.eval I.v) hX0
  -- the Remove Trees loop
  let R : Alloc n m → Alloc n m → Prop := fun Y Y' => ∃ r c, ¬ IsResented U Y r ∧
    TreeHeightGtOne U Y r ∧ ReduceTreesRun U Y r Y' c
  let Inv : Alloc n m → Prop := fun Y => IsSimple U Y
  let Done : Alloc n m → Prop := fun Y => ¬ ∃ r, ¬ IsResented U Y r ∧ TreeHeightGtOne U Y r
  have hRTspec : ∀ Y r, IsSimple U Y → ¬ IsResented U Y r →
      (∃ len, ReduceTreesRun U Y r ((RT n m I.graph U.a U.b Y r).eval I.v) len) ∧
        (RT n m I.graph U.a U.b Y r).queries I.v ≤ pR.eval (n + m) := by
    intro Y r hY hr
    exact hRT n m I U Y r (lemma_4_4 I hI U Y hY r hr).2.1
      (fun len Xs roots hpre hH => reduceTrees_progress_simple I hI U Y hY r hr len Xs roots hpre hH)
  have hstep : ∀ Y, Inv Y → ∀ Y', (a4Step U.a (fun X r => RT n m I.graph U.a U.b X r) Y).eval I.v =
      some Y' → R Y Y' ∧ Inv Y' := by
    intro Y hY Y' hY'
    simp only [a4Step, OracleProg.eval_bind, OracleProg.eval_ask] at hY'
    split_ifs at hY' with h
    · simp only [OracleProg.eval_bind, OracleProg.eval_ret, Option.some.injEq] at hY'
      subst hY'
      obtain ⟨hr1, hr2⟩ := Classical.choose_spec h
      rw [← isRes_iff] at hr1
      rw [← treeH_iff] at hr2
      obtain ⟨⟨len, hrun⟩, -⟩ := hRTspec Y _ hY hr1
      exact ⟨⟨_, len, hr1, hr2, hrun⟩, (lemma_4_4 I hI U Y hY _ hr1).2.2 _ len hrun⟩
    · simp at hY'
  have hdone : ∀ Y, Inv Y → (a4Step U.a (fun X r => RT n m I.graph U.a U.b X r) Y).eval I.v = none →
      Done Y := by
    intro Y hY hnone ⟨r, hr1, hr2⟩
    simp only [a4Step, OracleProg.eval_bind, OracleProg.eval_ask] at hnone
    split_ifs at hnone with h
    · simp at hnone
    · exact h ⟨r, fun h' => hr1 ((isRes_iff U Y r).2 h'), (treeH_iff U Y r).1 hr2⟩
  have hcost : ∀ Y, Inv Y → (a4Step U.a (fun X r => RT n m I.graph U.a U.b X r) Y).queries I.v ≤
      n * (1 + n) + pR.eval (n + m) := by
    intro Y hY
    simp only [a4Step, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.eval_ask,
      resL_length]
    split_ifs with h
    · simp only [OracleProg.queries_bind, OracleProg.queries_ret, add_zero]
      obtain ⟨hr1, -⟩ := Classical.choose_spec h
      rw [← isRes_iff] at hr1
      have := (hRTspec Y _ hY hr1).2
      omega
    · simp
  have hchain : ∀ (f : ℕ → Alloc n m) (len : ℕ), f 0 = G.eval I.v →
      (∀ i < len, R (f i) (f (i + 1))) → len < p4.eval n + 1 := by
    intro f len hf0 hf
    have hpre : Alg4Prefix U (G.eval I.v) len f
        (fun i => if h : i < len then Classical.choose (Classical.choose_spec (hf i h)) else 0) := by
      refine ⟨hf0, fun s hs => ?_⟩
      obtain ⟨hr1, hr2, hr3⟩ := Classical.choose_spec (Classical.choose_spec (hf s hs))
      exact ⟨_, hr1, hr2, by simpa [hs] using hr3⟩
    have := hbd4 _ _ _ hpre
    omega
  obtain ⟨hInv, hDone, hrtg, hq⟩ := OracleProg.loop_spec I.v
    (a4Step U.a (fun X r => RT n m I.graph U.a U.b X r)) Inv Done R _ hstep hdone hcost
    (p4.eval n + 1) (G.eval I.v) hX0 hchain
  obtain ⟨len, Xs, calls, hpre, hlen⟩ := prefix_of_rtg U _ _ hrtg
  have hrun : Alg4Run U (G.eval I.v)
      ((OracleProg.loop (a4Step U.a (fun X r => RT n m I.graph U.a U.b X r)) (p4.eval n + 1)
        (G.eval I.v)).eval I.v) :=
    ⟨len, Xs, calls, hpre, by rw [hlen]; exact hDone, hlen.symm⟩
  refine ⟨by simpa using hout4 _ hrun, ?_⟩
  -- the query bound
  have hgq : G.queries I.v ≤ n * pC.eval (n + m) :=
    greedyAux_queries _ I.v _ (fun X i => (hC n m I U X i).2) n
  have hp4 : p4.eval n ≤ p4.eval (n + m) := natPoly_eval_mono p4 (by omega)
  simp only [OracleProg.queries_bind, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one]
  calc G.queries I.v + (OracleProg.loop (a4Step U.a (fun X r => RT n m I.graph U.a U.b X r))
        (p4.eval n + 1) (G.eval I.v)).queries I.v
      ≤ n * pC.eval (n + m) + (p4.eval n + 1) * (n * (1 + n) + pR.eval (n + m)) := by
        gcongr
    _ ≤ (n + m) * pC.eval (n + m) +
        (p4.eval (n + m) + 1) * ((n + m) * (1 + (n + m)) + pR.eval (n + m)) := by
        gcongr <;> omega
