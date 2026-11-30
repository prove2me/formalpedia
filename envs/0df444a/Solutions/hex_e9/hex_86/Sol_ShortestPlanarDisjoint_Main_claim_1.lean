-- Prove2me | solution 1 for ShortestPlanarDisjoint.Main.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T02:58:32.872693+00:00
-- url     : https://prove2.me/submissions/9315cfdd-aacb-4ca0-97ce-9e8e6ed2fd44

import Definitions.hex_85.hex_4b.Def_ShortestPlanarDisjoint_Main_PortContributions

set_option autoImplicit false
open ShortestPlanarDisjoint.Main

lemma br_eq' {R : Type*} [CommRing R] (w : Vec2 R) (p : Fin 2) :
    bracket (portVector (otherPort p)) w = w p := by
  fin_cases p <;>
    simp [bracket, portVector, otherPort, switchMatrix, Fin.sum_univ_two]

lemma br_lin {R : Type*} [CommRing R] (v : Vec2 R) (M : Mat2 R) (w : Vec2 R) :
    bracket v (M.mulVec w) = ∑ k, bracket v (M.mulVec (portVector k)) * w k := by
  simp [bracket, portVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma consmk {h : ℕ} (k : Fin 2) (a' : Fin h → Fin 2) (m : ℕ) (hm : m + 1 < h + 1) :
    (Fin.cons k a' : Fin (h+1) → Fin 2) ⟨m+1, hm⟩ = a' ⟨m, by omega⟩ :=
  Fin.cons_succ (α := fun _ => Fin 2) k a' ⟨m, by omega⟩

lemma ppw_cons {R : Type*} [CommRing R] {h : ℕ} (ts : Fin (h + 2) → Mat2 R)
    (vi vj : Vec2 R) (k : Fin 2) (a' : Fin h → Fin 2) :
    pathPortWeight ts vi vj (Fin.cons k a' : Fin (h+1) → Fin 2) =
      bracket vi ((ts 0).mulVec (portVector k)) *
        pathPortWeight (fun i => ts i.succ) (portVector (otherPort k)) vj a' := by
  unfold pathPortWeight
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases e with ⟨e, he⟩
  cases e with
  | zero =>
    by_cases hh : 0 < h
    · simp [hh, consmk]
    · simp [hh]
  | succ m =>
    by_cases hh : m + 1 < h
    · simp [hh, consmk]
    · simp [hh, consmk]

lemma pps {R : Type*} [CommRing R] : ∀ (h : ℕ) (ts : Fin (h + 1) → Mat2 R) (vi vj : Vec2 R),
    pathPortSum ts vi vj = bracket vi ((transport (List.ofFn ts)).mulVec vj)
  | 0, ts, vi, vj => by
      simp [pathPortSum, pathPortWeight, transport]
  | h+1, ts, vi, vj => by
      unfold pathPortSum
      rw [← (Fin.consEquiv (fun _ : Fin (h+1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
      change ∑ k, ∑ a', pathPortWeight ts vi vj (Fin.cons (α := fun _ => Fin 2) k a') = _
      simp only [ppw_cons, ← Finset.mul_sum]
      have := fun k => pps h (fun i => ts i.succ) (portVector (otherPort k)) vj
      unfold pathPortSum at this
      simp only [this, br_eq']
      conv_rhs => rw [show transport (List.ofFn ts) = ts 0 * transport (List.ofFn fun i => ts i.succ) by
        simp [transport, List.ofFn_succ], ← Matrix.mulVec_mulVec, br_lin vi (ts 0)]

theorem solution {R : Type*} [CommRing R] [CharP R 2] {h : ℕ}
    (ts : Fin (h + 1) → Mat2 R) (ti tj : R) :
    pathPortSum ts (terminalVector ti) (terminalVector tj) =
      bracket (terminalVector ti)
        ((transport (List.ofFn ts)).mulVec (terminalVector tj)) :=
  pps h ts _ _
