-- Prove2me | solution 2 for LefebvreVariations.kissing_number_seven_lower
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T21:58:43.485171+00:00
-- url     : https://prove2.me/submissions/1975191f-a366-4fd6-85b2-ee288c70499e

import Mathlib
import Definitions.hex_77.hex_0a.Def_KissingNumber
open KissingNumber
open scoped InnerProductSpace

noncomputable def ι {d : ℕ} (N : ℕ) (v : Fin d → ℤ) : Ambient d :=
  (Real.sqrt N)⁻¹ • (WithLp.toLp 2 (fun i => (v i : ℝ)))

lemma ι_inner {d : ℕ} (N : ℕ) (hN : 0 < N) (v w : Fin d → ℤ) :
    ⟪ι N v, ι N w⟫_ℝ = ((∑ i, v i * w i : ℤ) : ℝ) / N := by
  have hs : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  simp only [ι, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← hs]; ring

lemma ι_norm {d : ℕ} (N : ℕ) (hN : 0 < N) (v : Fin d → ℤ) (hv : ∑ i, v i * v i = N) :
    ‖ι N v‖ = 1 := by
  have h := ι_inner N hN v v
  rw [hv, real_inner_self_eq_norm_sq] at h
  push_cast at h
  rw [div_self (by exact_mod_cast hN.ne')] at h
  have := norm_nonneg (ι N v)
  nlinarith [sq_nonneg (‖ι N v‖ - 1)]

lemma ι_inj {d : ℕ} (N : ℕ) (hN : 0 < N) : Function.Injective (ι (d := d) N) := by
  intro v w h
  have hc : (Real.sqrt N)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hN))
  simp only [ι] at h
  have h2 := smul_right_injective _ hc h
  funext i
  have := congrArg (fun x : Ambient d => x i) h2
  simp at this
  exact_mod_cast this

theorem kiss_of (d N : ℕ) (hN : 0 < N) (S : List (Fin d → ℤ))
    (hnorm : ∀ v ∈ S, ∑ i, v i * v i = N)
    (hinner : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 2 * ∑ i, v i * w i ≤ N)
    (hnodup : S.Nodup) : (S.length : ℕ∞) ≤ kissingNumber d := by
  classical
  let C : KissingConfig d :=
    { points := (S.map (ι N)).toFinset
      unit_norm := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact ι_norm N hN v (hnorm v hv)
      inner_le := by
        intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        rw [ι_inner N hN, div_le_iff₀ (by exact_mod_cast hN)]
        have := hinner v hv w hw (fun h => hxy (by rw [h]))
        have : (2 : ℝ) * ((∑ i, v i * w i : ℤ) : ℝ) ≤ N := by exact_mod_cast this
        linarith }
  have hcard : C.points.card = S.length := by
    show (S.map (ι N)).toFinset.card = S.length
    rw [List.toFinset_card_of_nodup (hnodup.map (ι_inj N hN)), List.length_map]
  rw [← hcard]
  exact le_iSup (fun C : KissingConfig d => (C.points.card : ℕ∞)) C

/-- vectors with exactly two nonzero entries `±a` -/
def twoNZ (d : ℕ) (a : ℤ) : List (Fin d → ℤ) :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    if i < j then [a, -a].flatMap fun s => [a, -a].map fun t =>
      fun k => if k = i then s else if k = j then t else 0
    else []

/-- supports of the weight-4 words of the [7,3] simplex code (complements of Fano lines) -/
def supps : List (List ℕ) := [[2, 4, 5, 6], [0, 3, 5, 6], [0, 1, 4, 6], [0, 1, 2, 5], [1, 2, 3, 6], [0, 2, 3, 4], [1, 3, 4, 5]]

/-- `±1` on a support, with signs given by the bits of `m` -/
def signed (s : List ℕ) (m : ℕ) : Fin 7 → ℤ :=
  fun k => match s.idxOf? k.val with
    | some j => if m.testBit j then -1 else 1
    | none => 0

def C7 : List (Fin 7 → ℤ) :=
  (supps.flatMap fun s => (List.range 16).map (signed s)) ++
  ((List.finRange 7).flatMap fun i => [2, -2].map fun a => fun k => if k = i then a else 0)

def dot7 (v w : Fin 7 → ℤ) : ℤ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 + v 4 * w 4 + v 5 * w 5 + v 6 * w 6

lemma dot7_eq (v w : Fin 7 → ℤ) : dot7 v w = ∑ i, v i * w i := by
  simp [dot7, Fin.sum_univ_seven]

def pairOK : List (Fin 7 → ℤ) → Bool
  | [] => true
  | a :: r => r.all (fun b => decide (2 * dot7 a b ≤ 4)) && pairOK r

lemma pairOK_spec : ∀ l, pairOK l = true → l.Pairwise (fun a b => 2 * dot7 a b ≤ 4) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a r ih =>
    intro h
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (ih h.2)

lemma C7_len : C7.length = 126 := by decide +kernel
lemma C7_norm : C7.all (fun v => dot7 v v == 4) = true := by decide +kernel
lemma C7_pairs : pairOK C7 = true := by decide +kernel

theorem solution : (126 : ℕ∞) ≤ kissingNumber 7 := by
  have hp := pairOK_spec C7 C7_pairs
  have hsym : Symmetric (fun a b : Fin 7 → ℤ => 2 * dot7 a b ≤ 4) := by
    intro a b h; simp only [dot7] at h ⊢; linarith
  have hnorm : ∀ v ∈ C7, ∑ i, v i * v i = 4 := by
    intro v hv
    have := List.all_eq_true.mp C7_norm v hv
    rw [← dot7_eq]; simpa using this
  have hnodup : C7.Nodup := by
    refine hp.imp_of_mem ?_
    intro a b ha _ hab heq
    subst heq
    have := hnorm a ha
    rw [← dot7_eq] at this
    omega
  haveI : Std.Symm (fun a b : Fin 7 → ℤ => 2 * dot7 a b ≤ 4) := ⟨fun a b h => hsym h⟩
  have h := kiss_of 7 4 (by norm_num) C7 hnorm (fun v hv w hw hvw => by
    rw [← dot7_eq]; exact hp.forall hv hw hvw) hnodup
  rw [C7_len] at h
  exact_mod_cast h
