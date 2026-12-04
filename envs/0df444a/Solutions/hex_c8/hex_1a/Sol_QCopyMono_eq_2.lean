-- Prove2me | solution 1 for QCopyMono.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:07:06.635606+00:00
-- url     : https://prove2.me/submissions/7021e2c4-fc13-4890-baf8-df8bca75db45

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_18.hex_d0.Def_QCopyMono_Influence

open QAlgorithms
open QCopyMono (sgn influence fourierCoeff edgeViolProb)

namespace QCopyMonoEq2

lemma flip_flip {n : ℕ} (x : Qubits n) (i : Fin n) :
    QCopyMono.flip (QCopyMono.flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [QCopyMono.flip]
  · simp [QCopyMono.flip, Function.update_of_ne h]

lemma flip_self {n : ℕ} (x : Qubits n) (i : Fin n) : QCopyMono.flip x i i = !x i := by
  simp [QCopyMono.flip]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

/-- Flipping coordinate `i` is an involution of the cube. -/
def flipPerm {n : ℕ} (i : Fin n) : Equiv.Perm (Qubits n) :=
  Function.Involutive.toPerm (fun x => QCopyMono.flip x i) (fun x => flip_flip x i)

lemma sum_flip {n : ℕ} (i : Fin n) (g : Qubits n → ℝ) :
    ∑ x, g (QCopyMono.flip x i) = ∑ x, g x :=
  Equiv.sum_comp (flipPerm i) g

lemma viol_ind {n : ℕ} (f : Qubits n → Bool) (x : Qubits n) (i : Fin n) :
    (if (x i = false ∧ f x = true ∧ f (QCopyMono.flip x i) = false) ∨
        (x i = true ∧ f x = false ∧ f (QCopyMono.flip x i) = true) then (1 : ℝ) else 0) =
      ((if f x ≠ f (QCopyMono.flip x i) then (1 : ℝ) else 0) -
        (sgn (f x) - sgn (f (QCopyMono.flip x i))) * sgn (x i) / 2) / 2 := by
  cases x i <;> cases f x <;> cases f (QCopyMono.flip x i) <;> norm_num [sgn]

lemma sum_dir {n : ℕ} (f : Qubits n → Bool) (i : Fin n) :
    ∑ x : Qubits n, (sgn (f x) - sgn (f (QCopyMono.flip x i))) * sgn (x i) =
      2 * ∑ x : Qubits n, sgn (f x) * sgn (x i) := by
  have h := sum_flip i (fun x => sgn (f (QCopyMono.flip x i)) * sgn (x i))
  simp only [flip_flip, flip_self, sgn_not, mul_neg, Finset.sum_neg_distrib] at h
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  linarith

lemma sum_viol {n : ℕ} (f : Qubits n → Bool) (i : Fin n) :
    ∑ x : Qubits n, (if (x i = false ∧ f x = true ∧ f (QCopyMono.flip x i) = false) ∨
        (x i = true ∧ f x = false ∧ f (QCopyMono.flip x i) = true) then (1 : ℝ) else 0) =
      (((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ) -
        ∑ x : Qubits n, sgn (f x) * sgn (x i)) / 2 := by
  simp_rw [viol_ind f]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, sum_dir,
    Finset.natCast_card_filter]
  ring

end QCopyMonoEq2

open QCopyMonoEq2 in
theorem solution (n : ℕ) (hn : 1 ≤ n) (f : Qubits n → Bool) :
    QCopyMono.edgeViolProb f =
      (QCopyMono.influence f - ∑ i : Fin n, QCopyMono.fourierCoeff f {i}) / (2 * n) := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold QCopyMono.edgeViolProb QCopyMono.influence QCopyMono.fourierCoeff
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [sum_viol f, Finset.prod_singleton]
  have hg : ∑ i : Fin n, (∑ x : Qubits n, sgn (f x) * sgn (x i)) / 2 ^ n =
      (∑ i : Fin n, ∑ x : Qubits n, sgn (f x) * sgn (x i)) / 2 ^ n := by
    rw [Finset.sum_div]
  have hs : ∑ i : Fin n, (((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ) -
        ∑ x : Qubits n, sgn (f x) * sgn (x i)) / 2 =
      ((∑ i : Fin n, ((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ)) -
        ∑ i : Fin n, ∑ x : Qubits n, sgn (f x) * sgn (x i)) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hc : ∑ i : Fin n,
        ((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ) / 2 ^ n =
      (∑ i : Fin n, ((Finset.univ.filter fun x => f x ≠ f (QCopyMono.flip x i)).card : ℝ)) /
        2 ^ n := by
    rw [Finset.sum_div]
  rw [hg, hs, hc]
  field_simp
