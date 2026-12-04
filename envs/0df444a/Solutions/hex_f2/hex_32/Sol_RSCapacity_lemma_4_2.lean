-- Prove2me | solution 1 for RSCapacity.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:23:05.534765+00:00
-- url     : https://prove2.me/submissions/8cab790a-7aa2-4ab5-801c-d1e73d10569e

import Mathlib
import Definitions.hex_95.hex_0f.Def_RSCapacity_LocalConstraints

open Polynomial

set_option autoImplicit false

open RSCapacity

private theorem taylorWitness {F : Type*} [Field F] (r : ℕ) (α y : F)
    (P : F[X]) (hPy : P.eval α = y) :
    ∃ E : F[X], X ^ r ∣ E ∧
      C y + (∑ j : Fin r, (-1 : F[X]) ^ ((j : ℕ) + 2) * X ^ ((j : ℕ) + 1) *
        (hasseDeriv ((j : ℕ) + 1) P).comp (C α + X)) + X * E =
        (hasseDeriv 0 P).comp (C α + X) := by
  classical
  let a : F[X] := C α + X
  let p := P.map (C : F →+* F[X])
  let q := taylor a p
  let D := fun j : ℕ => (hasseDeriv j P).comp a
  have hfull : q.eval (-X) = C y := by
    change (taylor a p).eval (-X) = C y
    rw [taylor_eval, show (-X : F[X]) + a = C α by dsimp [a]; ring]
    simpa only [p, eval_map_apply, hPy]
  have hc (j : ℕ) : q.coeff j = D j := by
    have hm : hasseDeriv j p = (hasseDeriv j P).map (C : F →+* F[X]) := by
      apply Polynomial.ext
      intro i
      simp only [p, hasseDeriv_coeff, coeff_map, map_mul, map_natCast]
    change (taylor a p).coeff j = (hasseDeriv j P).comp a
    rw [taylor_coeff, hm, eval_map] <;> rfl
  have htail : (X : F[X]) ^ (r + 1) ∣
      q.eval (-X) - ∑ j ∈ Finset.range (r + 1), q.coeff j * (-X) ^ j := by
    rw [eval_eq_sum_range' (p := q) (n := (r + 1) + (q.natDegree + 1)) (by omega),
      Finset.sum_range_add _ (r + 1) (q.natDegree + 1), add_sub_cancel_left]
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
    exact pow_dvd_pow_of_dvd_of_le (show (X : F[X]) ∣ -X from ⟨-1, by ring⟩) (by omega)
  rw [hfull, Finset.sum_range_succ'] at htail
  simp only [hc, pow_zero, mul_one] at htail
  obtain ⟨k, hk⟩ := htail
  refine ⟨X ^ r * (-k), ⟨-k, rfl⟩, ?_⟩
  let S := fun j : ℕ => (-1 : F[X]) ^ (j + 2) * X ^ (j + 1) * D (j + 1)
  have hs (j : ℕ) : S j = -(D (j + 1) * (-X) ^ (j + 1)) := by
    dsimp only [S]
    rw [show (-X : F[X]) = (-1) * X by ring, mul_pow,
      pow_succ (-1 : F[X]) (j + 1)]
    ring
  change C y + (∑ j : Fin r, S j) + X * (X ^ r * -k) = D 0
  rw [Fin.sum_univ_eq_sum_range S r]
  simp only [hs, Finset.sum_neg_distrib]
  rw [pow_succ (X : F[X]) r] at hk
  linear_combination hk

theorem solution {F : Type*} [Field F] (r m : ℕ) (hr : 1 ≤ r) (α y : F)
    (Q : MvPolynomial (Fin (r + 2)) F) (P : F[X]) (hPy : P.eval α = y)
    (hQ : ObeysLocal r m α y Q) :
    (X : F[X]) ^ m ∣ MvPolynomial.aeval (Fin.cases (motive := fun _ => F[X]) (C α + X)
      (fun j : Fin (r + 1) => (hasseDeriv (j : ℕ) P).comp (C α + X))) Q := by
  classical
  obtain ⟨E, hE, hy⟩ := taylorWitness r α y P hPy
  let D := fun j : ℕ => (hasseDeriv j P).comp (C α + X)
  let w : Fin (r + 2) → F[X] := Fin.cases (motive := fun _ => F[X]) X
    (Fin.cases (motive := fun _ => F[X]) E (fun j : Fin r => D (j.val + 1)))
  let v : Fin (r + 2) → F[X] := Fin.cases (motive := fun _ => F[X]) (C α + X)
    (fun j : Fin (r + 1) => D j.val)
  have wT : w 0 = X := rfl
  have wE : w 1 = E := by rw [← Fin.succ_zero_eq_one]; rfl
  have wD (j : Fin r) : w j.succ.succ = D (j.val + 1) := rfl
  have hv : (fun i => MvPolynomial.aeval w (localSubstMap r α y i)) = v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [localSubstMap, v, wT, Polynomial.algebraMap_apply]
    · refine Fin.cases ?_ (fun t => ?_) j
      · change MvPolynomial.aeval w (localSubstMap r α y (0 : Fin (r + 1)).succ) = D 0
        simpa [localSubstMap, wT, wE, wD, D, Polynomial.algebraMap_apply] using hy
      · simp [localSubstMap, v, wD, D, Fin.val_succ]
  change X ^ m ∣ MvPolynomial.aeval v Q
  have heval : MvPolynomial.aeval w (localSubst r α y Q) = MvPolynomial.aeval v Q := by
    rw [localSubst, MvPolynomial.aeval_bind₁, hv]
  rw [← heval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Finset.dvd_sum
  intro e he
  have hweight : m ≤ e 0 + r * e 1 :=
    le_of_not_gt fun h => (MvPolynomial.mem_support_iff.mp he) (hQ e h)
  have hsplit : (∏ i, w i ^ e i) = (X ^ e 0 * E ^ e 1) *
      ∏ j : Fin r, w j.succ.succ ^ e j.succ.succ := by
    simp only [Fin.prod_univ_succ, Fin.succ_zero_eq_one, wT, wE, mul_assoc]
  rw [hsplit]
  refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
  refine (pow_dvd_pow (X : F[X]) hweight).trans ?_
  rw [pow_add, pow_mul]
  exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow_of_dvd hE _)
