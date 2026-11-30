-- Prove2me | solution 1 for LefebvreVariations.kissing_number_six_lower
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:59:31.16961+00:00
-- url     : https://prove2.me/submissions/51d71c31-6e74-419f-85fb-582f020dc5a0

import Definitions.hex_77.hex_0a.Def_KissingNumber


namespace E6Kissing

/-- A root is stored as `[a0, a1, a2, a3, a4, c]`, standing for `(a0, …, a4, c√3) / 2`.
`dot` is four times the real inner product. -/
def dot : List ℤ → List ℤ → ℤ
  | [a0, a1, a2, a3, a4, c], [b0, b1, b2, b3, b4, d] =>
      a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + 3 * c * d
  | _, _ => 0

/-- The 40 roots `±e_i ± e_j` of `D5`, doubled. -/
def typeA : List (List ℤ) :=
  (List.range 5).flatMap fun i => (List.range 5).flatMap fun j =>
    if i < j then
      [2, -2].flatMap fun s => [2, -2].map fun t =>
        ((List.range 5).map fun k => if k = i then s else if k = j then t else 0) ++ [0]
    else []

/-- All `±1` sign vectors of length `n`. -/
def signs : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (signs n).flatMap fun v => [1 :: v, -1 :: v]

/-- The 32 vectors `(±1, …, ±1, c)`, with `c = 1` for an even number of `-1` and `c = -1` for odd. -/
def typeB : List (List ℤ) :=
  (signs 5).map fun v => v ++ [if v.count (-1) % 2 == 0 then 1 else -1]

def roots : List (List ℤ) := typeA ++ typeB

def pairOK : List (List ℤ) → Bool
  | [] => true
  | v :: rest => rest.all (fun w => decide (dot v w ≤ 4)) && pairOK rest

theorem roots_length : roots.length = 72 := by decide +kernel

theorem roots_norm : roots.all (fun v => v.length == 6 && dot v v == 8) = true := by
  decide +kernel

theorem roots_pair : pairOK roots = true := by decide +kernel

theorem pairwise_of_pairOK : ∀ l : List (List ℤ), pairOK l = true →
    l.Pairwise (fun v w => dot v w ≤ 4)
  | [], _ => List.Pairwise.nil
  | v :: rest, h => by
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (pairwise_of_pairOK rest h.2)

theorem dot_comm (v w : List ℤ) (hv : v.length = 6) (hw : w.length = 6) :
    dot v w = dot w v := by
  match v, w, hv, hw with
  | [a0, a1, a2, a3, a4, c], [b0, b1, b2, b3, b4, d], _, _ => simp only [dot]; ring

open KissingNumber

/-- Embedding `[a0, …, a4, c] ↦ (a0, …, a4, c√3) / √8`. -/
noncomputable def toE (v : List ℤ) : Ambient 6 :=
  WithLp.toLp 2 (fun i : Fin 6 =>
    if (i : ℕ) < 5 then (v.getD i 0 : ℝ) / Real.sqrt 8
    else (v.getD 5 0 : ℝ) * Real.sqrt 3 / Real.sqrt 8)

theorem inner_toE (v w : List ℤ) (hv : v.length = 6) (hw : w.length = 6) :
    inner ℝ (toE v) (toE w) = (dot v w : ℝ) / 8 := by
  match v, w, hv, hw with
  | [a0, a1, a2, a3, a4, c], [b0, b1, b2, b3, b4, d], _, _ =>
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h0 : Real.sqrt 8 ≠ 0 := by positivity
    simp [toE, PiLp.inner_apply, Fin.sum_univ_six, dot]
    field_simp
    rw [h8]
    linear_combination (↑c * ↑d * 8 : ℝ) * h3

end E6Kissing

open KissingNumber E6Kissing in
theorem solution : (72 : ℕ∞) ≤ kissingNumber 6 := by
  have hlen : ∀ v ∈ roots, v.length = 6 ∧ dot v v = 8 := by
    intro v hv
    have := List.all_eq_true.mp roots_norm v hv
    simpa using this
  have hpw := pairwise_of_pairOK roots roots_pair
  have hsym : roots.Pairwise (fun v w => dot v w ≤ 4 ∧ dot w v ≤ 4) :=
    hpw.imp_of_mem fun {v w} hv hw h =>
      ⟨h, by rwa [dot_comm w v (hlen w hw).1 (hlen v hv).1]⟩
  have : Std.Symm (fun v w : List ℤ => dot v w ≤ 4 ∧ dot w v ≤ 4) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  have hself : ∀ v ∈ roots, inner ℝ (toE v) (toE v) = 1 := by
    intro v hv
    rw [inner_toE v v (hlen v hv).1 (hlen v hv).1, (hlen v hv).2]
    norm_num
  have hpair : ∀ v ∈ roots, ∀ w ∈ roots, v ≠ w → inner ℝ (toE v) (toE w) ≤ 1 / 2 := by
    intro v hv w hw hne
    have hd : dot v w ≤ 4 := (hsym.forall hv hw hne).1
    rw [inner_toE v w (hlen v hv).1 (hlen w hw).1]
    have : (dot v w : ℝ) ≤ 4 := by exact_mod_cast hd
    linarith
  have hnd : (roots.map toE).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp_of_mem fun {v w} hv hw hd heq => ?_
    have h1 : inner ℝ (toE v) (toE w) = 1 := by rw [← heq]; exact hself v hv
    rw [inner_toE v w (hlen v hv).1 (hlen w hw).1] at h1
    have : (dot v w : ℝ) ≤ 4 := by exact_mod_cast hd
    linarith
  let C : KissingConfig 6 :=
    { points := (roots.map toE).toFinset
      unit_norm := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        rw [norm_eq_sqrt_real_inner, hself v hv, Real.sqrt_one]
      inner_le := by
        intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hpair v hv w hw (fun h => hxy (h ▸ rfl)) }
  have hcard : C.points.card = 72 := by
    show (roots.map toE).toFinset.card = 72
    rw [List.toFinset_card_of_nodup hnd, List.length_map, roots_length]
  have := le_iSup (fun C : KissingConfig 6 => (C.points.card : ℕ∞)) C
  rw [hcard] at this
  exact_mod_cast this
