-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.clearing_denominators
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:23:12.011299+00:00
-- url     : https://prove2.me/submissions/48981c83-7402-4811-a161-6176270dd7f4

import Definitions.hex_17.hex_16.Def_PolynomialPackingMM_IntegerRecursion_IdentityInterface

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_dcad06f2

lemma den_dvd_of_mem (D : IdentityData) (q : ℚ) (hq : q ∈ D.left ++ D.right ++ D.decode) :
    q.den ∣ (D.denominator : ℕ) := by
  have h : (⟨q.den, q.den_pos⟩ : ℕ+) ∣ D.denominator := by
    unfold IdentityData.denominator
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact PNat.dvd_iff.mp h

lemma getD_den_dvd (D : IdentityData) (l : List ℚ)
    (hl : ∀ q ∈ l, q.den ∣ (D.denominator : ℕ)) (n : ℕ) :
    (l[n]?.getD 0).den ∣ (D.denominator : ℕ) := by
  cases h : l[n]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact hl x (List.mem_of_getElem? h)

lemma clear_cast (D : IdentityData) (q : ℚ) (hq : q.den ∣ (D.denominator : ℕ)) :
    ((D.clearCoefficient q : ℤ) : ℚ) = q * ((D.denominator : ℕ) : ℚ) := by
  obtain ⟨c, hc⟩ := hq
  unfold IdentityData.clearCoefficient
  rw [hc, Nat.mul_div_cancel_left _ q.den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

lemma left_cast (D : IdentityData) (ν a : ℕ) :
    ((D.clearCoefficient (D.leftCoeff ν a) : ℤ) : ℚ) =
      D.leftCoeff ν a * ((D.denominator : ℕ) : ℚ) := by
  apply clear_cast
  apply getD_den_dvd
  intro q hq
  apply den_dvd_of_mem
  simp [hq]

lemma right_cast (D : IdentityData) (ν a : ℕ) :
    ((D.clearCoefficient (D.rightCoeff ν a) : ℤ) : ℚ) =
      D.rightCoeff ν a * ((D.denominator : ℕ) : ℚ) := by
  apply clear_cast
  apply getD_den_dvd
  intro q hq
  apply den_dvd_of_mem
  simp [hq]

lemma output_cast (D : IdentityData) (o ν : ℕ) :
    ((D.clearCoefficient (D.outputCoeff o ν) : ℤ) : ℚ) =
      D.outputCoeff o ν * ((D.denominator : ℕ) : ℚ) := by
  apply clear_cast
  apply getD_den_dvd
  intro q hq
  apply den_dvd_of_mem
  simp [hq]

lemma part1 (D : IdentityData) (hC : D.Correct) (o a b : Fin (D.v ^ 2)) :
    (∑ ν : Fin D.r, D.clearCoefficient (D.leftCoeff ν a) *
      D.clearCoefficient (D.rightCoeff ν b) * D.clearCoefficient (D.outputCoeff o ν)) =
    (D.delta : ℤ) * (if o.val / D.v = a.val / D.v ∧ a.val % D.v = b.val / D.v ∧
      o.val % D.v = b.val % D.v then 1 else 0) := by
  have h := hC.2.2.2 o a b
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [left_cast, right_cast, output_cast]
  have e : ∀ ν : Fin D.r, D.leftCoeff ν a * ((D.denominator : ℕ) : ℚ) *
      (D.rightCoeff ν b * ((D.denominator : ℕ) : ℚ)) *
      (D.outputCoeff o ν * ((D.denominator : ℕ) : ℚ)) =
      (D.leftCoeff ν a * D.rightCoeff ν b * D.outputCoeff o ν) *
        ((D.denominator : ℕ) : ℚ) ^ 3 := by
    intro ν; ring
  rw [Finset.sum_congr rfl (fun ν _ => e ν), ← Finset.sum_mul, h]
  unfold IdentityData.delta
  push_cast [PNat.pow_coe]
  split_ifs <;> ring

def pairEquiv (v : ℕ) (hv : 0 < v) : Fin v × Fin v ≃ Fin (v ^ 2) where
  toFun x := ⟨x.1.val * v + x.2.val, by
    have h1 := x.1.isLt; have h2 := x.2.isLt; nlinarith⟩
  invFun a := (⟨a.val / v, by
      apply Nat.div_lt_of_lt_mul; exact lt_of_lt_of_eq a.isLt (sq v)⟩,
    ⟨a.val % v, Nat.mod_lt _ hv⟩)
  left_inv x := by
    obtain ⟨p, q⟩ := x
    ext
    · simp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hv, Nat.div_eq_of_lt q.isLt, zero_add]
    · simp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
  right_inv a := by
    ext
    simp only
    exact Nat.div_add_mod' a.val v

lemma pairEquiv_val (v : ℕ) (hv : 0 < v) (p q : Fin v) :
    (pairEquiv v hv (p, q)).val = p.val * v + q.val := rfl

lemma fin_div (v : ℕ) (p q : Fin v) : (p.val * v + q.val) / v = p.val := by
  have hv : 0 < v := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hv, Nat.div_eq_of_lt q.isLt, zero_add]

lemma fin_mod (v : ℕ) (p q : Fin v) : (p.val * v + q.val) % v = q.val := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]

lemma reindex {M : Type*} [AddCommMonoid M] (v : ℕ) (hv : 0 < v) (g : Fin (v ^ 2) → M) :
    ∑ a : Fin (v ^ 2), g a = ∑ p : Fin v, ∑ q : Fin v, g (pairEquiv v hv (p, q)) := by
  rw [← (pairEquiv v hv).sum_comp, Fintype.sum_prod_type]

lemma part2 (D : IdentityData) (hv : 2 ≤ D.v) (hC : D.Correct) (s : ℕ+)
    (A B : ℕ → Matrix (Fin (s : ℕ)) (Fin (s : ℕ)) ℤ) (i k : Fin D.v) :
    D.blockOutput s A B (i.val * D.v + k.val) =
      (D.delta : ℤ) • ∑ j : Fin D.v, A (i.val * D.v + j.val) * B (j.val * D.v + k.val) := by
  have hv0 : 0 < D.v := by omega
  have hik : i.val * D.v + k.val < D.v ^ 2 := by
    have := i.isLt; have := k.isLt
    nlinarith
  have hdiv : (i.val * D.v + k.val) / D.v = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hv0, Nat.div_eq_of_lt k.isLt, zero_add]
  have hmod : (i.val * D.v + k.val) % D.v = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  have P1 : ∀ a b : Fin (D.v ^ 2),
      (∑ ν : Fin D.r, D.clearCoefficient (D.leftCoeff ν a) *
        D.clearCoefficient (D.rightCoeff ν b) *
        D.clearCoefficient (D.outputCoeff (i.val * D.v + k.val) ν)) =
      (D.delta : ℤ) * (if i.val = a.val / D.v ∧ a.val % D.v = b.val / D.v ∧
        k.val = b.val % D.v then 1 else 0) := by
    intro a b
    have := part1 D hC ⟨i.val * D.v + k.val, hik⟩ a b
    simp only [hdiv, hmod] at this
    exact this
  unfold IdentityData.blockOutput
  calc (∑ ν : Fin D.r, D.clearCoefficient (D.outputCoeff (i.val * D.v + k.val) ν) •
        ((∑ a : Fin (D.v ^ 2), D.clearCoefficient (D.leftCoeff ν a) • A a) *
          (∑ b : Fin (D.v ^ 2), D.clearCoefficient (D.rightCoeff ν b) • B b)))
      = ∑ ν : Fin D.r, ∑ a : Fin (D.v ^ 2), ∑ b : Fin (D.v ^ 2),
          (D.clearCoefficient (D.leftCoeff ν a) * D.clearCoefficient (D.rightCoeff ν b) *
            D.clearCoefficient (D.outputCoeff (i.val * D.v + k.val) ν)) • (A a * B b) := by
        apply Finset.sum_congr rfl
        intro ν _
        rw [Finset.sum_mul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [smul_mul_smul_comm, smul_smul]
        congr 1
        ring
    _ = ∑ a : Fin (D.v ^ 2), ∑ b : Fin (D.v ^ 2), ∑ ν : Fin D.r,
          (D.clearCoefficient (D.leftCoeff ν a) * D.clearCoefficient (D.rightCoeff ν b) *
            D.clearCoefficient (D.outputCoeff (i.val * D.v + k.val) ν)) • (A a * B b) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _ = ∑ a : Fin (D.v ^ 2), ∑ b : Fin (D.v ^ 2),
          ((D.delta : ℤ) * (if i.val = a.val / D.v ∧ a.val % D.v = b.val / D.v ∧
            k.val = b.val % D.v then 1 else 0)) • (A a * B b) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.sum_smul, P1 a b]
    _ = (D.delta : ℤ) • ∑ j : Fin D.v, A (i.val * D.v + j.val) * B (j.val * D.v + k.val) := by
        simp_rw [reindex D.v hv0]
        simp only [pairEquiv_val]
        simp only [fin_div, fin_mod, Fin.val_inj, ite_and]
        simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.smul_sum]

end P2M_dcad06f2

open P2M_dcad06f2
open PolynomialPackingMM.IntegerRecursion

theorem solution :
  ∀ D : IdentityData, 2 ≤ D.v → D.Correct →
  (∀ o a b : Fin (D.v ^ 2),
    (∑ ν : Fin D.r, D.clearCoefficient (D.leftCoeff ν a) *
      D.clearCoefficient (D.rightCoeff ν b) * D.clearCoefficient (D.outputCoeff o ν)) =
    (D.delta : ℤ) * (if o.val / D.v = a.val / D.v ∧ a.val % D.v = b.val / D.v ∧
      o.val % D.v = b.val % D.v then 1 else 0)) ∧
  (∀ (s : ℕ+) (A B : ℕ → Matrix (Fin (s : ℕ)) (Fin (s : ℕ)) ℤ)
    (i k : Fin D.v), D.blockOutput s A B (i.val * D.v + k.val) =
      (D.delta : ℤ) • ∑ j : Fin D.v, A (i.val * D.v + j.val) * B (j.val * D.v + k.val)) := by
  intro D hv hC
  exact ⟨fun o a b => part1 D hC o a b, fun s A B i k => part2 D hv hC s A B i k⟩
