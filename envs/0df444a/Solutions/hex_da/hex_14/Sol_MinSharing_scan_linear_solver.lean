-- Prove2me | solution 1 for MinSharing.scan_linear_solver
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:25:18.296287+00:00
-- url     : https://prove2.me/submissions/491a1594-72fa-4146-b378-adfedc0f638e

import Mathlib
import Definitions.hex_10.hex_3d.Def_MinSharing_CostedScan
set_option autoImplicit false
open MinSharing.Scan
noncomputable section
namespace LPScan
variable {I J X L : Type} {S : Source X L} {T : X → ℕ}

private theorem canIte {a b c d : X → ℝ}
    (ha : Can S T a) (hb : Can S T b) (hc : Can S T c) (hd : Can S T d) :
    Can S T (fun x => if a x ≤ b x then c x else d x) := by
  simpa only [sub_nonpos] using Can.branch (ha.sub hb) hc hd

private theorem canSum [Fintype J] (a : X → J → ℝ)
    (ha : ∀ j, Can S T (fun x => a x j)) : Can S T (fun x => ∑ j, a x j) := by
  classical
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Can.const (S:=S) (T:=T) 0)
  | @insert j s h ih => simpa [Finset.sum_insert h] using (ha j).add ih

private def scalar (a c : I → ℝ) : List I → ℝ
  | [] => 0
  | i :: l =>
    let z := scalar a c l
    if a i * z ≤ c i then z else c i / a i

private theorem scalarCan {a c : X → I → ℝ} (ha : ∀ i, Can S T (fun x => a x i))
    (hc : ∀ i, Can S T (fun x => c x i)) (l : List I) :
    Can S T (fun x => scalar (a x) (c x) l) := by
  induction l with
  | nil => exact Can.const 0
  | cons i l ih => exact canIte ((ha i).mul ih) (hc i) ih ((hc i).div (ha i))

private theorem scalar_spec (a c : I → ℝ)
    (hz : ∀ i, a i = 0 → 0 ≤ c i)
    (hp : ∀ i j, a i < 0 → 0 < a j → a i * c j ≤ a j * c i)
    (l : List I) : ∀ j ∈ l, a j * scalar a c l ≤ c j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let z := scalar a c l
    intro j hj
    simp only [scalar]
    change a j * (if a i * z ≤ c i then z else c i / a i) ≤ c j
    split
    · next h => rcases List.mem_cons.mp hj with rfl|h' <;> [exact h; exact ih j h']
    next h =>
      have bad := lt_of_not_ge h
      have ne : a i ≠ 0 := by
        intro e
        rw [e,zero_mul] at bad
        exact bad.not_ge (hz i e)
      rcases List.mem_cons.mp hj with rfl|h'
      · rw [mul_div_cancel₀ _ ne]
      have good : a j * z ≤ c j := ih j h'
      rcases ne.lt_or_gt with hn|hn
      · rcases lt_or_ge 0 (a j) with hj'|hj'
        · rw [← mul_div_assoc, div_le_iff_of_neg hn, mul_comm (c j)]
          exact hp i j hn hj'
        · exact le_trans (mul_le_mul_of_nonpos_left
            ((lt_div_iff_of_neg hn).mpr (by rwa [mul_comm])).le hj') good
      · rcases lt_or_ge (a j) 0 with hj'|hj'
        · rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm (c j)]
          exact hp j i hj' hn
        · exact le_trans (mul_le_mul_of_nonneg_left
            ((div_lt_iff₀ hn).mpr (by rwa [mul_comm])).le hj') good

private def row (a v : I → ℝ) : I ⊕ I × I → ℝ
  | .inl i => if a i ≤ 0 then (if 0 ≤ a i then v i else 0) else 0
  | .inr (i,j) => if 0 ≤ a i then 0 else if a j ≤ 0 then 0 else a j * v i - a i * v j

private theorem rowCan (a v : X → I → ℝ) (ha : ∀ i, Can S T (fun x => a x i))
    (hv : ∀ i, Can S T (fun x => v x i)) (r : I ⊕ I × I) :
    Can S T (fun x => row (a x) (v x) r) := by
  have zero := Can.const (S:=S) (T:=T) 0
  rcases r with i|⟨i,j⟩
  · exact canIte (ha i) zero (canIte zero (ha i) (hv i) zero) zero
  · exact canIte zero (ha i) zero (canIte (ha j) zero zero
      (((ha j).mul (hv i)).sub ((ha i).mul (hv j))))

private def project {d : ℕ} (A : I → Fin (d+1) → ℝ) (r : I ⊕ I × I) (j : Fin d) :=
  row (fun i => A i 0) (fun i => A i j.succ) r

private theorem rowSum {d : ℕ} (A : I → Fin (d+1) → ℝ) (b : I → ℝ)
    (r : I ⊕ I × I) (y : Fin d → ℝ) :
    (∑ j, project A r j * y j) ≤ row (fun i => A i 0) b r ↔
    0 ≤ row (fun i => A i 0) (fun i => b i - ∑ j, A i j.succ * y j) r := by
  rcases r with i|⟨i,j⟩
  · simp only [project,row]
    split_ifs <;> simp
  · simp only [project,row]
    split_ifs <;> simp [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    constructor <;> intro h <;> linarith


private theorem solverFin (d : ℕ) (I : Type) [Fintype I] :
    ∃ solve : (I → Fin d → ℝ) → (I → ℝ) → (Fin d → ℝ),
      (∀ (A : I → Fin d → ℝ) (b : I → ℝ), (∃ y : Fin d → ℝ, ∀ i, ∑ j, A i j * y j ≤ b i) →
        ∀ i, ∑ j, A i j * solve A b j ≤ b i) ∧
      ∀ {X L : Type} (S : Source X L) (T : X → ℕ) (A : X → I → Fin d → ℝ) (b : X → I → ℝ),
        (∀ i j, Can S T (fun x => A x i j)) → (∀ i, Can S T (fun x => b x i)) →
        ∀ j, Can S T (fun x => solve (A x) (b x) j) := by
  classical
  induction d generalizing I with
  | zero =>
    refine ⟨fun _ _ _ => 0, ?_, ?_⟩
    · rintro A b ⟨y,h⟩ i
      simpa using h i
    · intro X L S T A b ha hb j
      exact Can.const _
  | succ d ih =>
    obtain ⟨solve, spec, can⟩ := ih (I ⊕ I × I)
    let a := fun (A : I → Fin (d+1) → ℝ) i => A i 0
    let tail := fun (A : I → Fin (d+1) → ℝ) b => solve (project A) (row (a A) b)
    let c := fun (A : I → Fin (d+1) → ℝ) (b : I → ℝ) i =>
      b i - ∑ j, A i j.succ * tail A b j
    let head := fun A b => scalar (a A) (c A b) Finset.univ.toList
    refine ⟨fun A b => Fin.cons (head A b) (tail A b), ?_, ?_⟩
    · rintro A b ⟨y,h⟩
      have hproj : ∃ z : Fin d → ℝ, ∀ r, ∑ j, project A r j * z j ≤ row (a A) b r := by
        let R := fun i => b i - ∑ j : Fin d, A i j.succ * y j.succ
        have hf (i) : A i 0 * y 0 ≤ R i := by
          rw [le_sub_iff_add_le]
          simpa only [Fin.sum_univ_succ] using h i
        refine ⟨fun j => y j.succ, fun r => (rowSum A b r _).mpr ?_⟩
        change 0 ≤ row (a A) R r
        rcases r with i|⟨i,j⟩
        · simp only [row, a]
          split_ifs with hi hi' <;> try exact le_rfl
          simpa [le_antisymm hi hi'] using hf i
        · simp only [row,a]
          split_ifs with hi hj <;> try exact le_rfl
          have h1 := mul_le_mul_of_nonneg_left (hf i) (le_of_not_ge hj)
          have h2 := mul_le_mul_of_nonpos_left (hf j) (le_of_not_ge hi)
          linarith
      have ht (r) : 0 ≤ row (a A) (c A b) r :=
        (rowSum A b r _).mp (spec _ _ hproj r)
      have hz (i) (e : a A i = 0) : 0 ≤ c A b i := by
        simpa [row,e] using ht (.inl i)
      have hp (i j) (hi : a A i < 0) (hj : 0 < a A j) :
          a A i * c A b j ≤ a A j * c A b i := by
        simpa [row,not_le.mpr hi,not_le.mpr hj] using ht (.inr (i,j))
      intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact le_sub_iff_add_le.mp (scalar_spec _ _ hz hp Finset.univ.toList i (by simp))
    · intro X L S T A b hA hb
      have ha (i) : Can S T (fun x => a (A x) i) := hA i 0
      have ht (j) : Can S T (fun x => tail (A x) (b x) j) :=
        can S T (fun x => project (A x)) (fun x => row (a (A x)) (b x))
          (fun r k => rowCan _ (fun x i => A x i k.succ) ha (fun i => hA i k.succ) r)
          (rowCan _ _ ha hb) j
      have hc (i) : Can S T (fun x => c (A x) (b x) i) :=
        (hb i).sub (canSum (fun x j => A x i j.succ * tail (A x) (b x) j)
          (fun j => (hA i j.succ).mul (ht j)))
      intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using
          scalarCan (a := fun x => a (A x)) (c := fun x => c (A x) (b x)) ha hc Finset.univ.toList
      | succ k => simpa only [Fin.cons_succ] using ht k

end LPScan
theorem solution (I J : Type) [Fintype I] [Fintype J] :
    ∃ solve : (I → J → ℝ) → (I → ℝ) → (J → ℝ),
      (∀ (A : I → J → ℝ) (b : I → ℝ), (∃ y : J → ℝ, ∀ i, ∑ j, A i j * y j ≤ b i) →
        ∀ i, ∑ j, A i j * solve A b j ≤ b i) ∧
      ∀ {X L : Type} (S : Source X L) (T : X → ℕ) (A : X → I → J → ℝ) (b : X → I → ℝ),
        (∀ i j, Can S T (fun x => A x i j)) → (∀ i, Can S T (fun x => b x i)) →
        ∀ j, Can S T (fun x => solve (A x) (b x) j) := by

  let e := (Fintype.equivFin J).symm
  obtain ⟨solve, spec, can⟩ := LPScan.solverFin (Fintype.card J) I
  let B := fun (A : I → J → ℝ) i k => A i (e k)
  refine ⟨fun A b j => solve (B A) b (e.symm j), ?_, ?_⟩
  · rintro A b ⟨y,hy⟩ i
    have h : ∃ z : Fin (Fintype.card J) → ℝ, ∀ r, ∑ k, B A r k * z k ≤ b r :=
      ⟨fun k => y (e k), fun r => (e.sum_comp (fun j => A r j * y j)).trans_le (hy r)⟩
    rw [← e.sum_comp]
    simpa only [Equiv.symm_apply_apply] using spec _ _ h i
  · intro X L S T A b hA hb j
    exact can S T (fun x => B (A x)) b (fun i k => hA i (e k)) hb (e.symm j)
