-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FKLMPS.copy_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:35.633282+00:00
-- url     : https://prove2.me/submissions/66c77f90-02b8-4321-9790-f39b0b88843e

import Theorems.hex_5d.hex_01.Thm_NetworkEquilibriumCLS_LinearNash_localMaxCut_dominated
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut

open Finset NetworkEquilibriumCLS.LinearNash

theorem node_bias (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (q : Fin G.n) (L : List (Fin G.n)) (hL : L.Nodup)
    (hN : ∀ r, symW G.edgeW q r = if r ∈ L then G.wt q * G.wt r else 0) (hq : 0 < G.wt q)
    (c : Bool)
    (hdom : ((L.filter (fun r => b r = c)).map G.wt).sum <
      ((L.filter (fun r => b r = !c)).map G.wt).sum) : b q = c := by
  apply NetworkEquilibriumCLS.LinearNash.localMaxCut_dominated G.edgeW b hb q L.toFinset c
  have hc : ∑ r ∈ L.toFinsetᶜ, symW G.edgeW q r = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [hN r, if_neg (by simpa using hr)]
  have key : ∀ d : Bool, ∑ r ∈ L.toFinset.filter (fun r => b r = d), symW G.edgeW q r =
      G.wt q * ((L.filter (fun r => b r = d)).map G.wt).sum := by
    intro d
    have e : L.toFinset.filter (fun r => b r = d) = (L.filter (fun r => b r = d)).toFinset := by
      ext r; simp
    rw [e, List.sum_toFinset _ (hL.filter _), ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [hN r, if_pos (List.mem_of_mem_filter hr)]
  rw [hc, add_zero, key, key]
  exact Nat.mul_lt_mul_of_pos_left hdom hq

theorem ND_sum_split {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem ND_sum_const {α : Type} (l : List α) (f : α → ℕ) (ρ : ℕ) (h : ∀ r ∈ l, f r = ρ) :
    (l.map f).sum = l.length * ρ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h a (by simp), ih (fun r hr => h r (by simp [hr]))]; ring

theorem solution (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (F z Nx T η : Fin G.n) (Rη RT : List (Fin G.n)) (o : Bool)
    (hLη : (F :: z :: Nx :: T :: Rη).Nodup)
    (hNη : ∀ r, symW G.edgeW η r = if r ∈ F :: z :: Nx :: T :: Rη then G.wt η * G.wt r else 0)
    (hLT : (η :: RT).Nodup)
    (hNT : ∀ r, symW G.edgeW T r = if r ∈ η :: RT then G.wt T * G.wt r else 0)
    (hz : b z = o) (pη : 0 < G.wt η) (pT : 0 < G.wt T)
    (wFz : G.wt F = G.wt z) (w1 : G.wt Nx + G.wt T + (Rη.map G.wt).sum < G.wt F + G.wt z)
    (w2 : G.wt T + (Rη.map G.wt).sum < G.wt Nx) (w3 : (RT.map G.wt).sum < G.wt η) :
    (b F = o → b η = !o) ∧ (b F = !o → b η = !b Nx ∧ b T = b Nx) := by
  have split := fun (l : List (Fin G.n)) (d : Bool) =>
    ND_sum_split l (fun r => decide (b r = d)) G.wt
  have neg : ∀ d : Bool, (fun r => !decide (b r = d)) = (fun r => decide (b r = !d)) := by
    intro d; funext r; cases b r <;> cases d <;> rfl
  have sR := fun d => (neg d) ▸ split Rη d
  have sT := fun d => (neg d) ▸ split RT d
  have hT : ∀ e : Bool, b η = e → b T = !e := by
    intro e he
    apply node_bias G b hb T _ hLT hNT pT
    have := sT (!e)
    simp only [List.filter_cons, he, Bool.not_not]
    cases e <;> simp at this ⊢ <;> omega
  constructor
  · intro hF
    apply node_bias G b hb η _ hLη hNη pη
    have := sR (!o)
    simp only [List.filter_cons, hF, hz, Bool.not_not]
    cases o <;> cases hx : b Nx <;> cases ht : b T <;> simp [hx, ht] at this ⊢ <;> omega
  · intro hF
    have hη : b η = !b Nx := by
      apply node_bias G b hb η _ hLη hNη pη
      have := sR (!b Nx)
      simp only [List.filter_cons, hF, hz, Bool.not_not]
      cases o <;> cases hx : b Nx <;> cases ht : b T <;> simp [hx, ht] at this ⊢ <;> omega
    exact ⟨hη, by rw [hT _ hη, Bool.not_not]⟩
