-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinAlg_diff
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:17:55.42975+00:00
-- url     : https://prove2.me/submissions/7370dfbb-b285-407c-a3a6-23ca524f2506

import Definitions.hex_77.hex_f4.Def_HodgeComputerFPT_GysinAlg_Alt

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

section DiffProof

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

section CharZeroProof
variable [CharZero K]

omit [CharZero K] in
/-- Mixed equation (1/10): `d(a_{013}) = 0`. -/
lemma diff_rawA013 (f : Fin 6 → A) (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawA013 (K := K) f u0 u1 u3) = 0 := by
  unfold rawA013
  rw [covDer_totDiff_mul₂ (f 3) u3 (-5) 2 3 (by norm_num)]
  rw [show (-5 : ℤ) = (-2) + (-3) by norm_num, covDer_mul,
      covDer_inv (f 3) u3 2 (f 0) u0, covDer_inv (f 3) u3 3 (f 1) u1]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  have h1 : covDer (K := K) (f 3) u3 3 (f 1) * covDer (K := K) (f 3) u3 2 (f 0) *
      covDer (K := K) (f 3) u3 3 (f 1) = 0 := by
    rw [covDer_anticomm (f 3) u3 3 2 (f 1) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have h2 : covDer (K := K) (f 3) u3 2 (f 0) * covDer (K := K) (f 3) u3 2 (f 0) *
      covDer (K := K) (f 3) u3 3 (f 1) = 0 := by
    rw [covDer_mul_self, zero_mul]
  rw [h1, h2]
  simp

omit [CharZero K] in
/-- Mixed equation (2/10): `d(a_{124}) = 0` (duality of `d(a_{013}) = 0`). -/
lemma diff_rawA124 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA124 (K := K) f u1 u2 u4) = 0 := by
  rw [rawA124, map_neg, diff_rawA013 (swapF f) u2 u1 u4, neg_zero]

omit [CharZero K] in
/-- Mixed equation (3/10): `d(a_{134}) = 0`. -/
lemma diff_rawA134 (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA134 (K := K) f u1 u3 u4) = 0 := by
  unfold rawA134
  rw [map_smul, covDer_totDiff_mul₂ (f 4) u4 (-7) 3 4 (by norm_num)]
  rw [show (-7 : ℤ) = (-3) + (-4) by norm_num, covDer_mul,
      covDer_inv (f 4) u4 3 (f 1) u1, covDer_inv (f 4) u4 4 (f 3) u3]
  rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  have h1 : covDer (K := K) (f 4) u4 4 (f 3) * covDer (K := K) (f 4) u4 3 (f 1) *
      covDer (K := K) (f 4) u4 4 (f 3) = 0 := by
    rw [covDer_anticomm (f 4) u4 4 3 (f 3) (f 1), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have h2 : covDer (K := K) (f 4) u4 3 (f 1) * covDer (K := K) (f 4) u4 3 (f 1) *
      covDer (K := K) (f 4) u4 4 (f 3) = 0 := by
    rw [covDer_mul_self, zero_mul]
  rw [h1, h2]
  simp

/-- Mixed equation (4/10): `d(a_{023}) = b_{23}`. -/
lemma diff_rawA023 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawA023 (K := K) f u0 u2 u3) = rawB23 (K := K) f u2 u3 := by
  set ω0 := covDer (K := K) (f 3) u3 2 (f 0)
  set ω1 := covDer (K := K) (f 3) u3 3 (f 1)
  set ω2 := covDer (K := K) (f 3) u3 2 (f 2)
  set ω4 := covDer (K := K) (f 3) u3 4 (f 4)
  set ω5 := covDer (K := K) (f 3) u3 3 (f 5)
  have hω00 : ω0 * ω0 * ω1 = 0 := by rw [covDer_mul_self, zero_mul]
  have h101 : ω1 * ω0 * ω1 = 0 := by
    rw [covDer_anticomm (f 3) u3 3 2 (f 1) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have hLHS0 : deRhamTotalDiff K A (rawA023 (K := K) f u0 u2 u3) =
      -((u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1)) -
      (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1)) • (ω5 * ω0 * ω1) := by
    unfold rawA023
    rw [covDer_totDiff_mul₂ (f 3) u3 (-5) 2 3 (by norm_num)]
    rw [covDer_neg,
        show (-5 : ℤ) = (-1) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 4 (f 3) u3, covDer_self, smul_zero, smul_zero, zero_add]
    rw [show (-1 : ℤ) = 1 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 2 (f 2) u2]
    rw [show (1 : ℤ) = 3 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 2 (f 0) u0]
    change -(u3.unit⁻¹.1 • ((f 5 * u0.unit⁻¹.1) • (-(u2.unit⁻¹.1 ^ 2) • ω2) +
        u2.unit⁻¹.1 • (f 5 • (-(u0.unit⁻¹.1 ^ 2) • ω0) + u0.unit⁻¹.1 • ω5))) * ω0 * ω1 = _
    simp only [neg_mul, add_mul, smul_mul_assoc, smul_add, hω00, smul_zero, neg_zero, zero_add,
      smul_smul, neg_add, sub_eq_add_neg]
  have hrel3 : f 3 • ω2 * ω0 * ω1 = -(f 0 • (ω4 * ω0 * ω1) + f 1 • (ω5 * ω0 * ω1)) := by
    have h1 : f 3 • ω2 = -(f 4 • ω0 + f 0 • ω4 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer3_rel (K := K) hrel u3]; abel)
    rw [h1, neg_mul, neg_mul]
    simp only [add_mul, smul_mul_assoc, hω00, h101, smul_zero, zero_add, add_zero]
  have hterm2 : -((u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1)) =
      -((f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1)) -
      ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1)) := by
    have hp : -(u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) =
        (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (f 3 • ω2 * ω0 * ω1) := by
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul]
      congr 1
      linear_combination -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1) * isUnit_inv_mul u3
    rw [← neg_smul, hp, hrel3, smul_neg, smul_add, smul_smul, smul_smul, neg_add]
    have c1 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 0 =
        f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
      linear_combination (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u0
    have c2 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 1 =
        f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    rw [c1, c2, sub_eq_add_neg]
  have hsum5 : -(f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) -
      u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1) =
      f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
    have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      -(f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) -
          u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1)
        = -(f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) -
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u0.unit⁻¹.1)) := by
          rw [hu2, hu3]; ring
      _ = -(f 2 * f 3 + f 1 * f 5) * (u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = (f 0 * f 4) * (u0.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by
          have h' : -(f 2 * f 3 + f 1 * f 5) = f 0 * f 4 := by linear_combination -hrel
          rw [h']
      _ = (f 0 * u0.unit⁻¹.1) * (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by rw [hu0, one_mul]
  have hb23_def : rawB23 (K := K) f u2 u3 =
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) -
      (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) := by
    change (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • ((f 4 • ω5 - f 5 • ω4) * ω0 * ω1) = _
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hLHS0, hterm2, hb23_def, ← hsum5, sub_smul, neg_smul]
  abel

/-- Mixed equation (5/10): `d(a_{123}) = b_{23}`. -/
lemma diff_rawA123 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawA123 (K := K) f u1 u2 u3) = rawB23 (K := K) f u2 u3 := by
  set ω0 := covDer (K := K) (f 3) u3 2 (f 0)
  set ω1 := covDer (K := K) (f 3) u3 3 (f 1)
  set ω2 := covDer (K := K) (f 3) u3 2 (f 2)
  set ω4 := covDer (K := K) (f 3) u3 4 (f 4)
  set ω5 := covDer (K := K) (f 3) u3 3 (f 5)
  have hω00 : ω0 * ω0 * ω1 = 0 := by rw [covDer_mul_self, zero_mul]
  have h101 : ω1 * ω0 * ω1 = 0 := by
    rw [covDer_anticomm (f 3) u3 3 2 (f 1) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have hLHS0 : deRhamTotalDiff K A (rawA123 (K := K) f u1 u2 u3) =
      (u3.unit⁻¹.1 * (f 4 * u1.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) +
      (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1)) • (ω4 * ω0 * ω1) := by
    unfold rawA123
    rw [covDer_totDiff_mul₂ (f 3) u3 (-5) 2 3 (by norm_num)]
    rw [show (-5 : ℤ) = (-1) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 4 (f 3) u3, covDer_self, smul_zero, smul_zero, zero_add]
    rw [show (-1 : ℤ) = 1 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 2 (f 2) u2]
    rw [show (1 : ℤ) = 4 + (-3) by norm_num, covDer_mul,
        covDer_inv (f 3) u3 3 (f 1) u1]
    change u3.unit⁻¹.1 • ((f 4 * u1.unit⁻¹.1) • (-(u2.unit⁻¹.1 ^ 2) • ω2) +
        u2.unit⁻¹.1 • (f 4 • (-(u1.unit⁻¹.1 ^ 2) • ω1) + u1.unit⁻¹.1 • ω4)) * ω0 * ω1 = _
    simp only [add_mul, smul_mul_assoc, smul_add, h101, smul_zero, zero_add, smul_smul]
  have hrel3 : f 3 • ω2 * ω0 * ω1 = -(f 0 • (ω4 * ω0 * ω1) + f 1 • (ω5 * ω0 * ω1)) := by
    have h1 : f 3 • ω2 = -(f 4 • ω0 + f 0 • ω4 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer3_rel (K := K) hrel u3]; abel)
    rw [h1, neg_mul, neg_mul]
    simp only [add_mul, smul_mul_assoc, hω00, h101, smul_zero, zero_add, add_zero]
  have hterm2 : (u3.unit⁻¹.1 * (f 4 * u1.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) =
      (f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) +
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) := by
    have hp : (u3.unit⁻¹.1 * (f 4 * u1.unit⁻¹.1 * -(u2.unit⁻¹.1 ^ 2))) • (ω2 * ω0 * ω1) =
        (-(f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2)) • (f 3 • ω2 * ω0 * ω1) := by
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul]
      congr 1
      linear_combination (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1) * isUnit_inv_mul u3
    rw [hp, hrel3, neg_smul, smul_neg, neg_neg, smul_add, smul_smul, smul_smul]
    have c1 : f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 0 =
        f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 * f 1 =
        f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
      linear_combination (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u1
    rw [c1, c2]
  have hsum4 : f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 +
      u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1) =
      -(f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by
    have hu1 : f 1 * u1.unit⁻¹.1 = 1 := isUnit_mul_inv u1
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 +
          u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1)
        = f 0 * f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 +
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u3.unit⁻¹.1 * (u2.unit⁻¹.1 * u1.unit⁻¹.1)) := by
          rw [hu2, hu3]; ring
      _ = (f 2 * f 3 + f 0 * f 4) * (u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = -(f 1 * f 5) * (u1.unit⁻¹.1 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by
          have h' : f 2 * f 3 + f 0 * f 4 = -(f 1 * f 5) := by linear_combination hrel
          rw [h']
      _ = -((f 1 * u1.unit⁻¹.1) * (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2)) := by ring
      _ = -(f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) := by rw [hu1, one_mul]
  have hb23_def : rawB23 (K := K) f u2 u3 =
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) -
      (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) := by
    change (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • ((f 4 • ω5 - f 5 • ω4) * ω0 * ω1) = _
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hLHS0, hterm2, hb23_def, sub_eq_add_neg, ← neg_smul, ← hsum4, add_smul]
  abel

/-- Mixed equation (6/10): `d(a_{024}) = -b_{04}` (duality of `d(a_{023}) = b_{23}`). -/
lemma diff_rawA024 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA024 (K := K) f u0 u2 u4) = -rawB04 (K := K) f u0 u4 := by
  rw [rawA024, map_neg, diff_rawA023 (swapF_rel hrel) u2 u0 u4, rawB04]

/-- Mixed equation (7/10): `d(a_{014}) = -b_{04}` (duality of `d(a_{123}) = b_{23}`). -/
lemma diff_rawA014 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA014 (K := K) f u0 u1 u4) = -rawB04 (K := K) f u0 u4 := by
  rw [rawA014, map_neg, diff_rawA123 (swapF_rel hrel) u1 u0 u4, rawB04]

/-- Mixed equation (8/10): `d(a_{034}) = -b_{04}`. -/
lemma diff_rawA034 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA034 (K := K) f u0 u3 u4) = -rawB04 (K := K) f u0 u4 := by
  set ω0 := covDer (K := K) (f 4) u4 2 (f 0)
  set ω1 := covDer (K := K) (f 4) u4 3 (f 1)
  set ω2 := covDer (K := K) (f 4) u4 2 (f 2)
  set ω3 := covDer (K := K) (f 4) u4 4 (f 3)
  set ω5 := covDer (K := K) (f 4) u4 3 (f 5)
  have h003 : ω0 * ω0 * ω3 = 0 := by rw [covDer_mul_self, zero_mul]
  have h303 : ω3 * ω0 * ω3 = 0 := by
    rw [covDer_anticomm (f 4) u4 4 2 (f 3) (f 0), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have h313 : ω3 * ω1 * ω3 = 0 := by
    rw [covDer_anticomm (f 4) u4 4 3 (f 3) (f 1), neg_mul, mul_assoc, covDer_mul_self,
        mul_zero, neg_zero]
  have ht1 : deRhamTotalDiff K A
      ((3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3))) = 0 := by
    rw [map_smul, covDer_totDiff_mul₂ (f 4) u4 (-6) 2 4 (by norm_num)]
    rw [show (-6 : ℤ) = (-2) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 2 (f 0) u0, covDer_inv (f 4) u4 4 (f 3) u3]
    change (3 / 4 : K) • ((u0.unit⁻¹.1 • (-(u3.unit⁻¹.1 ^ 2) • ω3) +
        u3.unit⁻¹.1 • (-(u0.unit⁻¹.1 ^ 2) • ω0)) * ω0 * ω3) = 0
    simp only [add_mul, smul_mul_assoc, h003, h303, smul_zero, add_zero]
  have ht2 : deRhamTotalDiff K A
      ((f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3)) =
      (u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω5 * ω1 * ω3) -
      (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω0 * ω1 * ω3) := by
    rw [covDer_totDiff_mul₂ (f 4) u4 (-7) 3 4 (by norm_num)]
    rw [show (-7 : ℤ) = (-3) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 4 (f 4) u4, covDer_self, smul_zero, smul_zero, zero_add]
    rw [show (-3 : ℤ) = 1 + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 4 (f 3) u3]
    rw [show (1 : ℤ) = 3 + (-2) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 2 (f 0) u0]
    change u4.unit⁻¹.1 • ((f 5 * u0.unit⁻¹.1) • (-(u3.unit⁻¹.1 ^ 2) • ω3) +
        u3.unit⁻¹.1 • (f 5 • (-(u0.unit⁻¹.1 ^ 2) • ω0) + u0.unit⁻¹.1 • ω5)) * ω1 * ω3 = _
    simp only [add_mul, neg_mul, smul_mul_assoc, smul_add, neg_smul, smul_neg, smul_smul,
      h313, smul_zero, neg_zero, zero_add]
    rw [add_comm, sub_eq_add_neg]
    have c1 : u4.unit⁻¹.1 * (u3.unit⁻¹.1 * u0.unit⁻¹.1) = u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    have c2 : u4.unit⁻¹.1 * (u3.unit⁻¹.1 * (f 5 * u0.unit⁻¹.1 ^ 2)) =
        f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    rw [c1, c2]
  have ht3 : deRhamTotalDiff K A ((u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) =
      -((u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1) • (ω0 * ω1 * ω5)) := by
    rw [covDer_totDiff_mul₂ (f 4) u4 (-6) 3 3 (by norm_num)]
    rw [show (-6 : ℤ) = (-2) + (-4) by norm_num, covDer_mul,
        covDer_inv (f 4) u4 4 (f 4) u4, covDer_self, smul_zero, smul_zero, zero_add,
        covDer_inv (f 4) u4 2 (f 0) u0]
    change (u4.unit⁻¹.1 • (-(u0.unit⁻¹.1 ^ 2) • ω0)) * ω1 * ω5 = _
    simp only [neg_mul, smul_mul_assoc, neg_smul, smul_neg, smul_smul]
    have c1 : u4.unit⁻¹.1 * u0.unit⁻¹.1 ^ 2 = u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 := by ring
    rw [c1]
  have hLHS : deRhamTotalDiff K A (rawA034 (K := K) f u0 u3 u4) =
      (u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω5 * ω1) -
      (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω0 * ω1) +
      (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1) • (ω5 * ω0 * ω1) := by
    have hdef : rawA034 (K := K) f u0 u3 u4 =
        (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) := rfl
    rw [hdef, map_sub, map_add, ht1, zero_add, ht2, ht3, sub_neg_eq_add,
        covDer_cyclic (f 4) u4 3 3 4 (f 5) (f 1) (f 3),
        covDer_cyclic (f 4) u4 2 3 4 (f 0) (f 1) (f 3),
        covDer_cyclic (f 4) u4 2 3 3 (f 0) (f 1) (f 5)]
  have hRHS : -rawB04 (K := K) f u0 u4 =
      (u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω5 * ω1) -
      (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω0 * ω1) +
      (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1) • (ω5 * ω0 * ω1) := by
    have hb04 : rawB04 (K := K) f u0 u4 =
        (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 ^ 2) • ((f 3 • ω5 - f 5 • ω3) * ω2 * ω1) := rfl
    have hrel4 : f 3 • ω2 = -(f 2 • ω3 + f 4 • ω0 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer4_rel (K := K) hrel u4]; abel)
    have hpull : (u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 ^ 2) • ((f 3 • ω5 - f 5 • ω3) * ω2 * ω1) =
        (u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2) •
          ((f 3 • ω5 - f 5 • ω3) * (f 3 • ω2) * ω1) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul]
      congr 1
      linear_combination -(u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 ^ 2) * isUnit_inv_mul u3
    have h11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
    have h33 : ω3 * ω3 = 0 := covDer_mul_self _ _ _ _
    have h55 : ω5 * ω5 = 0 := covDer_mul_self _ _ _ _
    have h53 : ω5 * ω3 = -(ω3 * ω5) := covDer_anticomm (f 4) u4 3 4 (f 5) (f 3)
    have hmid : -((f 3 • ω5 - f 5 • ω3) * (f 3 • ω2) * ω1) =
        (f 0 * f 4) • (ω3 * ω5 * ω1) -
        (f 5 * f 4) • (ω3 * ω0 * ω1) +
        (f 3 * f 4) • (ω5 * ω0 * ω1) := by
      rw [hrel4, mul_neg, neg_mul, neg_neg]
      have hk1 : ω5 * ω1 * ω1 = 0 := by rw [mul_assoc, h11, mul_zero]
      have hk2 : ω3 * ω1 * ω1 = 0 := by rw [mul_assoc, h11, mul_zero]
      simp only [sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
        h33, h55, hk1, hk2, smul_zero, add_zero, sub_zero, zero_sub]
      rw [h53, neg_mul, neg_mul, smul_mul_assoc, smul_neg, smul_neg,
          smul_sub, smul_smul, smul_smul, smul_smul]
      have hc : -(f 2 * f 3) - f 1 * f 5 = f 0 * f 4 := by linear_combination -hrel
      have hcomb : -((f 2 * f 3) • (ω3 * ω5 * ω1)) - (f 1 * f 5) • (ω3 * ω5 * ω1) =
          (f 0 * f 4) • (ω3 * ω5 * ω1) := by
        rw [← neg_smul, ← sub_smul, hc]
      have c2 : f 4 * f 5 = f 5 * f 4 := mul_comm _ _
      have c3 : f 4 * f 3 = f 3 * f 4 := mul_comm _ _
      rw [c2, c3]
      calc
        -((f 2 * f 3) • (ω3 * ω5 * ω1)) +
            ((f 3 * f 4) • (ω5 * ω0 * ω1) - (f 5 * f 4) • (ω3 * ω0 * ω1)) +
            -((f 1 * f 5) • (ω3 * ω5 * ω1))
          = (-((f 2 * f 3) • (ω3 * ω5 * ω1)) - (f 1 * f 5) • (ω3 * ω5 * ω1)) -
            (f 5 * f 4) • (ω3 * ω0 * ω1) + (f 3 * f 4) • (ω5 * ω0 * ω1) := by abel
        _ = _ := by rw [hcomb]
    rw [hb04, hpull, ← smul_neg, hmid, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
    have hu0 : u0.unit⁻¹.1 * f 0 = 1 := isUnit_inv_mul u0
    have hu3 : u3.unit⁻¹.1 * f 3 = 1 := isUnit_inv_mul u3
    have hu4 : u4.unit⁻¹.1 * f 4 = 1 := isUnit_inv_mul u4
    have c1 : u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 0 * f 4) =
        u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
      calc
        u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 0 * f 4)
          = u0.unit⁻¹.1 * (u0.unit⁻¹.1 * f 0) * u3.unit⁻¹.1 * u4.unit⁻¹.1 * (u4.unit⁻¹.1 * f 4) := by ring
        _ = u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by rw [hu0, hu4, mul_one, mul_one]
    have c2 : u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 5 * f 4) =
        f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
      linear_combination (f 5 * u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1) * hu4
    have c3 : u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 3 * f 4) =
        u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 := by
      calc
        u0.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 * u4.unit⁻¹.1 ^ 2 * (f 3 * f 4)
          = u0.unit⁻¹.1 ^ 2 * (u3.unit⁻¹.1 * f 3) * u4.unit⁻¹.1 * (u4.unit⁻¹.1 * f 4) := by ring
        _ = u0.unit⁻¹.1 ^ 2 * u4.unit⁻¹.1 := by rw [hu3, hu4, mul_one, mul_one]
    rw [c1, c2, c3]
  rw [hLHS, hRHS]

/-- Mixed equation (9/10): `d(a_{234}) = b_{23}` (duality of `d(a_{034}) = -b_{04}`). -/
lemma diff_rawA234 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawA234 (K := K) f u2 u3 u4) = rawB23 (K := K) f u2 u3 := by
  have h := diff_rawA034 (K := K) (swapF_rel hrel) u2 u4 u3
  have hb : rawB04 (K := K) (swapF f) u2 u3 = rawB23 (K := K) f u2 u3 := by
    unfold rawB04
    have hcongr : ∀ (g : Fin 6 → A) (hg : g = f) (a b),
        rawB23 (K := K) g a b = rawB23 (K := K) f u2 u3 := by
      rintro _ rfl _ _; rfl
    exact hcongr (swapF (swapF f)) (swapF_swapF f) _ _
  rw [hb] at h
  rw [rawA234, map_neg, h, neg_neg]

/-- Closedness equation (1/2): `d(b_{23}) = 0` (direct, zero division by `f 0` or `f 1`!). -/
lemma diff_rawB23 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    deRhamTotalDiff K A (rawB23 (K := K) f u2 u3) = 0 := by
  set ω0 := covDer (K := K) (f 3) u3 2 (f 0)
  set ω1 := covDer (K := K) (f 3) u3 3 (f 1)
  set ω2 := covDer (K := K) (f 3) u3 2 (f 2)
  set ω4 := covDer (K := K) (f 3) u3 4 (f 4)
  set ω5 := covDer (K := K) (f 3) u3 3 (f 5)
  have hdef : rawB23 (K := K) f u2 u3 =
      (f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1) -
      (f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1) := by
    change (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • ((f 4 • ω5 - f 5 • ω4) * ω0 * ω1) = _
    rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  have h54 : ω5 * ω4 = -(ω4 * ω5) := covDer_anticomm (f 3) u3 3 4 (f 5) (f 4)
  have h1 : deRhamTotalDiff K A
      ((f 4 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω0 * ω1)) =
      (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1) -
      (2 : K) • ((f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω5 * ω0 * ω1)) := by
    rw [covDer_totDiff_mul₃ (f 3) u3 (-8) 3 2 3 (by norm_num)]
    rw [show (-8 : ℤ) = 0 + (-8) by norm_num, covDer_mul,
        show (-8 : ℤ) = -(2 * 4) by norm_num, covDer_inv_sq (f 3) u3 4 (f 3) u3,
        covDer_self, smul_zero, smul_zero, neg_zero, smul_zero, zero_add]
    rw [show (0 : ℤ) = 4 + (-(2 * 2)) by norm_num, covDer_mul,
        covDer_inv_sq (f 3) u3 2 (f 2) u2]
    change u3.unit⁻¹.1 ^ 2 • (f 4 • -((2 : K) • (u2.unit⁻¹.1 ^ 3 • ω2)) +
        u2.unit⁻¹.1 ^ 2 • ω4) * ω5 * ω0 * ω1 = _
    simp only [smul_add, smul_neg, add_mul, neg_mul, smul_mul_assoc, smul_smul]
    rw [smul_comm _ (2 : K), smul_smul, add_comm, sub_eq_add_neg]
    have c1 : u3.unit⁻¹.1 ^ 2 * u2.unit⁻¹.1 ^ 2 = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : u3.unit⁻¹.1 ^ 2 * f 4 * u2.unit⁻¹.1 ^ 3 = f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2 := by ring
    rw [c1, c2]
  have h2 : deRhamTotalDiff K A
      ((f 5 * u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω0 * ω1)) =
      -((u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1)) -
      (2 : K) • ((f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω4 * ω0 * ω1)) := by
    rw [covDer_totDiff_mul₃ (f 3) u3 (-9) 4 2 3 (by norm_num)]
    rw [show (-9 : ℤ) = (-1) + (-8) by norm_num, covDer_mul,
        show (-8 : ℤ) = -(2 * 4) by norm_num, covDer_inv_sq (f 3) u3 4 (f 3) u3,
        covDer_self, smul_zero, smul_zero, neg_zero, smul_zero, zero_add]
    rw [show (-1 : ℤ) = 3 + (-(2 * 2)) by norm_num, covDer_mul,
        covDer_inv_sq (f 3) u3 2 (f 2) u2]
    change u3.unit⁻¹.1 ^ 2 • (f 5 • -((2 : K) • (u2.unit⁻¹.1 ^ 3 • ω2)) +
        u2.unit⁻¹.1 ^ 2 • ω5) * ω4 * ω0 * ω1 = _
    simp only [smul_add, smul_neg, add_mul, neg_mul, smul_mul_assoc, smul_smul]
    rw [h54, neg_mul, neg_mul, smul_neg, smul_comm _ (2 : K), smul_smul, add_comm, sub_eq_add_neg]
    have c1 : u3.unit⁻¹.1 ^ 2 * u2.unit⁻¹.1 ^ 2 = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : u3.unit⁻¹.1 ^ 2 * f 5 * u2.unit⁻¹.1 ^ 3 = f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2 := by ring
    rw [c1, c2]
  have hrel3 : f 3 • ω2 = -(f 4 • ω0 + f 0 • ω4 + f 5 • ω1 + f 1 • ω5) :=
    eq_neg_of_add_eq_zero_left (by rw [← covDer3_rel (K := K) hrel u3]; abel)
  have h00 : ω0 * ω0 = 0 := covDer_mul_self _ _ _ _
  have h11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
  have h44 : ω4 * ω4 = 0 := covDer_mul_self _ _ _ _
  have h55 : ω5 * ω5 = 0 := covDer_mul_self _ _ _ _
  have h0401 : ω0 * ω4 * ω0 * ω1 = 0 := by
    have h04 : ω0 * ω4 = -(ω4 * ω0) := covDer_anticomm (f 3) u3 2 4 (f 0) (f 4)
    rw [h04, neg_mul, neg_mul, mul_assoc ω4, h00, mul_zero, zero_mul, neg_zero]
  have h0501 : ω0 * ω5 * ω0 * ω1 = 0 := by
    have h05 : ω0 * ω5 = -(ω5 * ω0) := covDer_anticomm (f 3) u3 2 3 (f 0) (f 5)
    rw [h05, neg_mul, neg_mul, mul_assoc ω5, h00, mul_zero, zero_mul, neg_zero]
  have h1401 : ω1 * ω4 * ω0 * ω1 = 0 := by
    have hcyc : ω1 * ω4 * ω0 = ω0 * ω1 * ω4 := covDer_cyclic (f 3) u3 3 4 2 (f 1) (f 4) (f 0)
    have h41 : ω4 * ω1 = -(ω1 * ω4) := covDer_anticomm (f 3) u3 4 3 (f 4) (f 1)
    rw [hcyc, mul_assoc (ω0 * ω1), h41, mul_neg, mul_assoc ω0, ← mul_assoc ω1, h11,
        zero_mul, mul_zero, neg_zero]
  have h1501 : ω1 * ω5 * ω0 * ω1 = 0 := by
    have hcyc : ω1 * ω5 * ω0 = ω0 * ω1 * ω5 := covDer_cyclic (f 3) u3 3 3 2 (f 1) (f 5) (f 0)
    have h51 : ω5 * ω1 = -(ω1 * ω5) := covDer_anticomm (f 3) u3 3 3 (f 5) (f 1)
    rw [hcyc, mul_assoc (ω0 * ω1), h51, mul_neg, mul_assoc ω0, ← mul_assoc ω1, h11,
        zero_mul, mul_zero, neg_zero]
  have hw2 : (f 4 • (f 3 • ω2 * ω5) - f 5 • (f 3 • ω2 * ω4)) * ω0 * ω1 =
      (f 2 * f 3) • (ω4 * ω5 * ω0 * ω1) := by
    rw [hrel3, neg_mul, neg_mul, sub_mul, sub_mul]
    simp only [add_mul, smul_mul_assoc, h0401, h0501, h1401, h1501, h44, h55,
      smul_zero, add_zero, zero_add, neg_add, neg_mul, neg_zero]
    simp only [h54, neg_mul, smul_neg, neg_neg, smul_smul]
    rw [← neg_smul, ← sub_smul]
    congr 1
    linear_combination -hrel
  rw [hdef, map_sub, h1, h2]
  have h2K : ∀ z : DeRhamAlg K A, (2 : K) • z = z + z := fun z => by
    rw [show (2 : K) = 1 + 1 by norm_num, add_smul, one_smul]
  have hcomb : (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1) -
      (2 : K) • ((f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω5 * ω0 * ω1)) -
      (-((u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1)) -
        (2 : K) • ((f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω4 * ω0 * ω1))) =
      (2 : K) • ((u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) • (ω4 * ω5 * ω0 * ω1)) -
      (2 : K) • ((u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3) •
        ((f 4 • (f 3 • ω2 * ω5) - f 5 • (f 3 • ω2 * ω4)) * ω0 * ω1)) := by
    have hsplit : (u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3) •
        ((f 4 • (f 3 • ω2 * ω5) - f 5 • (f 3 • ω2 * ω4)) * ω0 * ω1) =
        (f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω5 * ω0 * ω1) -
        (f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) • (ω2 * ω4 * ω0 * ω1) := by
      rw [sub_mul, sub_mul]
      simp only [smul_mul_assoc, smul_sub, smul_smul]
      congr 2
      · linear_combination (f 4 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u3
      · linear_combination (f 5 * u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u3
    rw [hsplit, smul_sub, h2K, h2K, h2K]
    abel
  rw [hcomb, hw2, smul_smul]
  have hu2 : u2.unit⁻¹.1 * f 2 = 1 := isUnit_inv_mul u2
  have hu3 : u3.unit⁻¹.1 * f 3 = 1 := isUnit_inv_mul u3
  have hc : u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3 * (f 2 * f 3) = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by
    calc
      u2.unit⁻¹.1 ^ 3 * u3.unit⁻¹.1 ^ 3 * (f 2 * f 3)
        = u2.unit⁻¹.1 ^ 2 * (u2.unit⁻¹.1 * f 2) * u3.unit⁻¹.1 ^ 2 * (u3.unit⁻¹.1 * f 3) := by ring
      _ = u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2 := by rw [hu2, hu3, mul_one, mul_one]
  rw [hc, sub_self]

/-- Closedness equation (2/2): `d(b_{04}) = 0` (duality of `d(b_{23}) = 0`). -/
lemma diff_rawB04 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u4 : IsUnit (f 4)) :
    deRhamTotalDiff K A (rawB04 (K := K) f u0 u4) = 0 :=
  diff_rawB23 (K := K) (swapF_rel hrel) u0 u4

end CharZeroProof

theorem gysinB_cech_eq_diff [CharZero K] {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    {i₀ i₁ i₂ : Fin 5}
    (u₀ : IsUnit (f i₀.castSucc)) (u₁ : IsUnit (f i₁.castSucc)) (u₂ : IsUnit (f i₂.castSucc)) :
    gysinB (K := K) f i₁ i₂ - gysinB f i₀ i₂ + gysinB f i₀ i₁ =
      deRhamDiff K A 2 (gysinA (K := K) f i₀ i₁ i₂) := by
  refine alt2_cech_eq (fun r => IsUnit (f r.castSucc)) (gysinB (K := K) f)
    (fun a b c => deRhamDiff K A 2 (gysinA (K := K) f a b c))
    (gysinB_swap f) (gysinB_diag f)
    (fun a b c => by rw [gysinA_swap01 f a b c, map_neg])
    (fun a b c => by rw [gysinA_swap12 f a b c, map_neg])
    (fun a c => by rw [gysinA_diag01 f a c, map_zero]) ?_ u₀ u₁ u₂
  intro a b c ua ub uc hab hbc
  apply Subtype.ext
  have hfin : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
      (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) ∨
      (a = 0 ∧ b = 1 ∧ c = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨
      (a = 1 ∧ b = 3 ∧ c = 4) ∨ (a = 2 ∧ b = 3 ∧ c = 4) := by
    clear * - a b c hab hbc; revert a b c hab hbc; decide
  rcases hfin with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [gysinB, gysinA, gysinAOrd]
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub; have h3 : IsUnit (f 3) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h1, h3] using (diff_rawA013 (K := K) f h0 h1 h3).symm
  · have h0 : IsUnit (f 0) := ua; have h2 : IsUnit (f 2) := ub; have h3 : IsUnit (f 3) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h2, h3] using (diff_rawA023 (K := K) hrel h0 h2 h3).symm
  · have h1 : IsUnit (f 1) := ua; have h2 : IsUnit (f 2) := ub; have h3 : IsUnit (f 3) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h1, h2, h3] using (diff_rawA123 (K := K) hrel h1 h2 h3).symm
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h1, h4] using (diff_rawA014 (K := K) hrel h0 h1 h4).symm
  · have h0 : IsUnit (f 0) := ua; have h2 : IsUnit (f 2) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h2, h4] using (diff_rawA024 (K := K) hrel h0 h2 h4).symm
  · have h1 : IsUnit (f 1) := ua; have h2 : IsUnit (f 2) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h1, h2, h4] using (diff_rawA124 (K := K) f h1 h2 h4).symm
  · have h0 : IsUnit (f 0) := ua; have h3 : IsUnit (f 3) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h0, h3, h4] using (diff_rawA034 (K := K) hrel h0 h3 h4).symm
  · have h1 : IsUnit (f 1) := ua; have h3 : IsUnit (f 3) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h1, h3, h4] using (diff_rawA134 (K := K) f h1 h3 h4).symm
  · have h2 : IsUnit (f 2) := ua; have h3 : IsUnit (f 3) := ub; have h4 : IsUnit (f 4) := uc
    simpa [gysinB, gysinA, gysinAOrd, deRhamDiff, h2, h3, h4] using (diff_rawA234 (K := K) hrel h2 h3 h4).symm

/-- Full closedness identity `d b = 0` for ALL `i₀ i₁ : Fin 5`! -/
theorem gysinB_diff_eq_zero [CharZero K] {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (i₀ i₁ : Fin 5) :
    deRhamDiff K A 3 (gysinB (K := K) f i₀ i₁) = 0 := by
  apply Subtype.ext
  change deRhamTotalDiff K A (gysinB (K := K) f i₀ i₁).1 = 0
  unfold gysinB
  split
  · split_ifs with h
    · exact diff_rawB23 hrel h.1 h.2
    · exact map_zero _
  · split_ifs with h
    · simp only [Submodule.coe_neg, map_neg, diff_rawB23 hrel h.1 h.2, neg_zero]
    · exact map_zero _
  · split_ifs with h
    · exact diff_rawB04 hrel h.1 h.2
    · exact map_zero _
  · split_ifs with h
    · simp only [Submodule.coe_neg, map_neg, diff_rawB04 hrel h.1 h.2, neg_zero]
    · exact map_zero _
  · exact map_zero _

end DiffProof

end FptCech

end

universe u v

theorem solution : FptCech.GysinAlgDiffBundle.{u, v} where
  gysinB_cech_eq_diff := fun {_} _ _ {_} _ _ {_} hrel {_ _ _} u0 u1 u2 =>
    FptCech.gysinB_cech_eq_diff hrel u0 u1 u2
  gysinB_diff_eq_zero := fun {_} _ _ {_} _ _ {_} hrel i0 i1 =>
    FptCech.gysinB_diff_eq_zero hrel i0 i1
