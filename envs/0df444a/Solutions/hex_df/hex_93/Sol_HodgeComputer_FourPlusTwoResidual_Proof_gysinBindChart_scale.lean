-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_scale
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:32:48.538985+00:00
-- url     : https://prove2.me/submissions/511d5200-5df3-44dc-99ab-7e5148f6ec83

import Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

private lemma phiFormVal_scale_expand {A : Type*} [CommRing A] [Algebra K A]
    (L : A) (z : Fin 5 → A) (p q s : Fin 5) :
    let dL : DeRhamAlg K A := ExteriorAlgebra.ι A (KaehlerDifferential.D K A L)
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 p * z p)) *
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 q * z q)) *
    ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 s * z s)) =
      L ^ (wt5 p + wt5 q + wt5 s) •
        (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
         ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
         ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
      (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
        (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
         ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
      (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
        (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
         ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
      (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
        (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
         ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))) := by
  intro dL
  have hdL_sq : dL * dL = 0 := ExteriorAlgebra.ι_sq_zero _
  have hdL_comm : ∀ x : KaehlerDifferential K A,
      dL * ExteriorAlgebra.ι A x = -(ExteriorAlgebra.ι A x * dL) := by
    intro x
    have h0 := ExteriorAlgebra.ι_sq_zero (R := A) (KaehlerDifferential.D K A L + x)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hdz : ∀ t : Fin 5,
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (L ^ wt5 t * z t)) =
        L ^ wt5 t • ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z t)) +
          (L ^ (wt5 t - 1) * ((wt5 t : A) * z t)) • dL := by
    intro t
    rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A (wt5 t),
      smul_smul, map_add, map_smul, map_smul, map_smul, smul_smul]
    congr 1; congr 1; ring
  have hwp : 1 ≤ wt5 p := by fin_cases p <;> decide
  have hwq : 1 ≤ wt5 q := by fin_cases q <;> decide
  have hws : 1 ≤ wt5 s := by fin_cases s <;> decide
  rw [hdz p, hdz q, hdz s]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
  have hk1 : dL * dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)) = 0 := by
    rw [hdL_sq, zero_mul]
  have hk2 : dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) * dL = 0 := by
    rw [hdL_comm, neg_mul, mul_assoc, hdL_sq, mul_zero, neg_zero]
  have hk3 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) * dL * dL = 0 := by
    rw [mul_assoc, hdL_sq, mul_zero]
  have hk4 : dL * dL * dL = 0 := by rw [hdL_sq, zero_mul]
  rw [hk1, hk2, hk3, hk4, smul_zero, smul_zero, smul_zero, smul_zero,
    add_zero, add_zero, add_zero]
  have hdL_comm' : ∀ x : KaehlerDifferential K A,
      ExteriorAlgebra.ι A x * dL = -(dL * ExteriorAlgebra.ι A x) := fun x => by
    rw [hdL_comm, neg_neg]
  have hm1 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) * dL *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)) =
      -(dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) := by
    rw [hdL_comm']; simp [neg_mul]
  have hm2 : ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) * dL =
      dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) := by
    calc ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) * dL
        = -(ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) * dL *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))) := by
            rw [mul_assoc, hdL_comm']; simp [mul_neg, mul_assoc]
      _ = dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) := by
            rw [hdL_comm']; simp [neg_mul]
  rw [hm1, hm2, smul_neg]
  have he0 : L ^ wt5 s * (L ^ wt5 q * L ^ wt5 p) = L ^ (wt5 p + wt5 q + wt5 s) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have he1 : L ^ wt5 s * (L ^ wt5 q * (L ^ (wt5 p - 1) * ((wt5 p : A) * z p))) =
      L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p) := by
    have : wt5 s + wt5 q + (wt5 p - 1) = wt5 p + wt5 q + wt5 s - 1 := by omega
    rw [← this, pow_add, pow_add]; ring
  have he2 : L ^ wt5 s * (L ^ (wt5 q - 1) * ((wt5 q : A) * z q) * L ^ wt5 p) =
      L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q) := by
    have : wt5 s + (wt5 q - 1) + wt5 p = wt5 p + wt5 q + wt5 s - 1 := by omega
    rw [← this, pow_add, pow_add]; ring
  have he3 : L ^ (wt5 s - 1) * ((wt5 s : A) * z s) * (L ^ wt5 q * L ^ wt5 p) =
      L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s) := by
    have : (wt5 s - 1) + wt5 q + wt5 p = wt5 p + wt5 q + wt5 s - 1 := by omega
    rw [← this, pow_add, pow_add]; ring
  rw [he0, he1, he2, he3]; abel

private lemma phiFormVal_scale_wt_sum (r m p q s : Fin 5) (hne : eps5 ![m, r, p, q, s] ≠ 0) :
    wt5 m + wt5 p + wt5 q + wt5 s = 6 - wt5 r := by
  have h6 : ∑ i : Fin 5, wt5 i = 6 := by decide
  have hbij : Function.Bijective ![m, r, p, q, s] := by
    by_contra hnb
    exact hne (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
  let e := Equiv.ofBijective ![m, r, p, q, s] hbij
  have hsum : ∑ i : Fin 5, wt5 (e i) = ∑ i : Fin 5, wt5 i := Equiv.sum_comp e wt5
  rw [Fin.sum_univ_five, h6] at hsum
  change wt5 m + wt5 r + wt5 p + wt5 q + wt5 s = 6 at hsum
  omega

private lemma phiFormVal_scale_kill_r {A : Type*} [CommRing A] [Algebra K A]
    (L : A) (z : Fin 5 → A) (r a b c d : Fin 5)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hne : eps5 ![a, r, b, c, d] ≠ 0) :
    let dL : DeRhamAlg K A := ExteriorAlgebra.ι A (KaehlerDifferential.D K A L)
    let v : Fin 5 → A := fun i => (wt5 i : A) * z i
    (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        ∑ m : Fin 5,
          ((L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
          (L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
          (L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
      else 0) = 0 := by
  intro dL v
  let C := L ^ (6 - wt5 r - 1)
  let W : Fin 5 → Fin 5 → DeRhamAlg K A := fun x y =>
    dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z x)) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z y))
  let G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A := fun m p q s =>
    (C * v m * v p * (eps5 ![m, r, p, q, s] : A)) • W q s -
    (C * v m * v q * (eps5 ![m, r, p, q, s] : A)) • W p s +
    (C * v m * v s * (eps5 ![m, r, p, q, s] : A)) • W p q
  let T : Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A := fun p q s =>
    if p < q ∧ q < s then ∑ m : Fin 5, G m p q s else 0
  change (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, T p q s) = 0
  have hG0 : ∀ m p q s : Fin 5, eps5 ![m, r, p, q, s] = 0 → G m p q s = 0 := fun m p q s h0 => by
    simp [G, h0]
  have hall : ∀ x : Fin 5, x = r ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    have hbij : Function.Bijective ![a, r, b, c, d] := by
      by_contra hnb
      exact hne (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
    obtain ⟨i, hi⟩ := hbij.2 x
    fin_cases i
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inr (Or.inl hi.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hi.symm)))
  have he1 : eps5 ![b, r, a, c, d] = -eps5 ![a, r, b, c, d] := by
    have : ![b, r, a, c, d] = ![a, r, b, c, d] ∘ Equiv.swap 0 2 := by funext i; fin_cases i <;> rfl
    rw [this, eps5_swap _ (by decide)]
  have he2 : eps5 ![c, r, a, b, d] = eps5 ![a, r, b, c, d] := by
    have : ![c, r, a, b, d] = (![a, r, b, c, d] ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3 := by
      funext i; fin_cases i <;> rfl
    rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
  have he3 : eps5 ![d, r, a, b, c] = -eps5 ![a, r, b, c, d] := by
    have : ![d, r, a, b, c] =
        ((![a, r, b, c, d] ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3) ∘ Equiv.swap 0 4 := by
      funext i; fin_cases i <;> rfl
    rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
  have hT_zero : ∀ p q s : Fin 5,
      (p, q, s) ∉ ({(b, c, d), (a, c, d), (a, b, d), (a, b, c)} : Finset (Fin 5 × Fin 5 × Fin 5)) →
      T p q s = 0 := by
    intro p q s hnot
    dsimp only [T]
    split_ifs with hord
    · refine Finset.sum_eq_zero fun m _ => hG0 m p q s ?_
      by_cases hpr : p = r
      · exact eps5_eq_zero_of_eq (a := 1) (b := 2) (by decide) hpr.symm
      · by_cases hqr : q = r
        · exact eps5_eq_zero_of_eq (a := 1) (b := 3) (by decide) hqr.symm
        · by_cases hsr : s = r
          · exact eps5_eq_zero_of_eq (a := 1) (b := 4) (by decide) hsr.symm
          · exfalso
            have hp := (hall p).resolve_left hpr
            have hq := (hall q).resolve_left hqr
            have hs := (hall s).resolve_left hsr
            simp only [Fin.lt_def] at hab hbc hcd hord
            rcases hp with rfl | rfl | rfl | rfl <;>
            rcases hq with rfl | rfl | rfl | rfl <;>
            rcases hs with rfl | rfl | rfl | rfl <;>
            first
            | omega
            | exact hnot (by simp)
    · rfl
  have hsum_eq : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, T p q s) =
      T b c d + T a c d + T a b d + T a b c := by
    have hflat : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, T p q s) =
        ∑ x : Fin 5 × Fin 5 × Fin 5, T x.1 x.2.1 x.2.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hflat]
    let S4 : Finset (Fin 5 × Fin 5 × Fin 5) := {(b, c, d), (a, c, d), (a, b, d), (a, b, c)}
    rw [← Finset.sum_subset (Finset.subset_univ S4) (fun x _ hx => hT_zero x.1 x.2.1 x.2.2 hx)]
    have h1 : (b, c, d) ∉ ({(a, c, d), (a, b, d), (a, b, c)} : Finset _) := by
      simp [ne_of_gt hab]
    have h2 : (a, c, d) ∉ ({(a, b, d), (a, b, c)} : Finset _) := by
      simp [ne_of_gt hbc]
    have h3 : (a, b, d) ∉ ({(a, b, c)} : Finset _) := by
      simp [ne_of_gt hcd]
    dsimp only [S4]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    abel
  have hTa : T b c d = G a b c d := by
    dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨hbc, hcd⟩).elim)]
    refine Finset.sum_eq_single a (fun m _ hma => hG0 m b c d ?_) (fun h => (h (Finset.mem_univ a)).elim)
    rcases hall m with rfl | rfl | rfl | rfl | rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
    · exact (hma rfl).elim
    · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
  have hTb : T a c d = G b a c d := by
    dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨lt_trans hab hbc, hcd⟩).elim)]
    refine Finset.sum_eq_single b (fun m _ hmb => hG0 m a c d ?_) (fun h => (h (Finset.mem_univ b)).elim)
    rcases hall m with rfl | rfl | rfl | rfl | rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
    · exact (hmb rfl).elim
    · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
  have hTc : T a b d = G c a b d := by
    dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨hab, lt_trans hbc hcd⟩).elim)]
    refine Finset.sum_eq_single c (fun m _ hmc => hG0 m a b d ?_) (fun h => (h (Finset.mem_univ c)).elim)
    rcases hall m with rfl | rfl | rfl | rfl | rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
    · exact (hmc rfl).elim
    · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
  have hTd : T a b c = G d a b c := by
    dsimp only [T]; rw [ite_eq_left_iff.mpr (fun h => (h ⟨hab, hbc⟩).elim)]
    refine Finset.sum_eq_single d (fun m _ hmd => hG0 m a b c ?_) (fun h => (h (Finset.mem_univ d)).elim)
    rcases hall m with rfl | rfl | rfl | rfl | rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
    · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
    · exact (hmd rfl).elim
  rw [hsum_eq, hTa, hTb, hTc, hTd]
  dsimp only [G]
  rw [he1, he2, he3]
  simp only [Int.cast_neg, mul_neg, neg_smul, sub_neg_eq_add]
  have hcomm : ∀ x y : Fin 5,
      C * v y * v x * (eps5 ![a, r, b, c, d] : A) = C * v x * v y * (eps5 ![a, r, b, c, d] : A) :=
    fun x y => by ring
  rw [hcomm a b, hcomm a c, hcomm a d, hcomm b c, hcomm b d, hcomm c d]
  abel

private lemma phiFormVal_scale_err {A : Type*} [CommRing A] [Algebra K A]
    (L : A) (z : Fin 5 → A) (r : Fin 5) :
    let dL : DeRhamAlg K A := ExteriorAlgebra.ι A (KaehlerDifferential.D K A L)
    (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
          ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
      else 0) = 0 := by
  intro dL
  let v : Fin 5 → A := fun i => (wt5 i : A) * z i
  have hcoeff : ∀ p q s : Fin 5, p < q ∧ q < s →
      (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
        ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
          (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
          (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
            (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))) =
      ∑ m : Fin 5,
        ((L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A)) •
          (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
        (L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A)) •
          (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
        (L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A)) •
          (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))) := by
    intro p q s _
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hne : eps5 ![m, r, p, q, s] = 0
    · simp [hne]
    · have hwt := phiFormVal_scale_wt_sum r m p q s hne
      have hwp : 1 ≤ wt5 p := by fin_cases p <;> decide
      have hexp : wt5 m + (wt5 p + wt5 q + wt5 s - 1) = 6 - wt5 r - 1 := by omega
      have hL : L ^ wt5 m * L ^ (wt5 p + wt5 q + wt5 s - 1) = L ^ (6 - wt5 r - 1) := by
        rw [← pow_add, hexp]
      rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
      have h1 : (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A) *
          (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) =
          L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A) := by
        dsimp only [v]; rw [← hL]; ring
      have h2 : (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A) *
          (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) =
          L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A) := by
        dsimp only [v]; rw [← hL]; ring
      have h3 : (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A) *
          (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) =
          L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A) := by
        dsimp only [v]; rw [← hL]; ring
      rw [h1, h2, h3]
  have hrew : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
          ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
            (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
      else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          ∑ m : Fin 5,
            ((L ^ (6 - wt5 r - 1) * v m * v p * (eps5 ![m, r, p, q, s] : A)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
            (L ^ (6 - wt5 r - 1) * v m * v q * (eps5 ![m, r, p, q, s] : A)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
            (L ^ (6 - wt5 r - 1) * v m * v s * (eps5 ![m, r, p, q, s] : A)) •
              (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
        else 0 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => by split_ifs with h <;> [exact hcoeff p q s h; rfl]
  rw [hrew]
  fin_cases r
  · exact phiFormVal_scale_kill_r L z 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  · exact phiFormVal_scale_kill_r L z 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
  · exact phiFormVal_scale_kill_r L z 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
  · exact phiFormVal_scale_kill_r L z 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
  · exact phiFormVal_scale_kill_r L z 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide)

theorem phiFormVal_scale {A : Type*} [CommRing A] [Algebra K A] (L : A) (z : Fin 5 → A) (r : Fin 5) :
    phiFormVal (K := K)
      (fun m => (wt5 m : A) * (L ^ wt5 m * z m))
      (fun s => KaehlerDifferential.D K A (L ^ wt5 s * z s)) r =
    L ^ (6 - wt5 r) •
      phiFormVal (K := K)
        (fun m => (wt5 m : A) * z m)
        (fun s => KaehlerDifferential.D K A (z s)) r := by
  let dL : DeRhamAlg K A := ExteriorAlgebra.ι A (KaehlerDifferential.D K A L)
  unfold phiFormVal sumTriplesVal
  simp only [phiFormVal_scale_expand L z, smul_add, smul_sub, Finset.smul_sum]
  have hsplit : ∀ (f g : Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A),
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, if p < q ∧ q < s then f p q s + g p q s else 0) =
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, if p < q ∧ q < s then f p q s else 0) +
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, if p < q ∧ q < s then g p q s else 0) := by
    intro f g
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have hmain : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        ((∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) *
          L ^ (wt5 p + wt5 q + wt5 s)) •
          (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
           ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
      else 0) =
      L ^ (6 - wt5 r) •
        ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
          if p < q ∧ q < s then
            (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
          else 0 := by
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [smul_smul]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, r, p, q, s] = 0
      · simp [hne]
      · have hwt := phiFormVal_scale_wt_sum r m p q s hne
        rw [← hwt, pow_add, pow_add, pow_add]; ring
    · rw [smul_zero]
  have hcomb : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
      if p < q ∧ q < s then
        (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
          (L ^ (wt5 p + wt5 q + wt5 s) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
            ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))))
      else 0) =
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          ((∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) *
            L ^ (wt5 p + wt5 q + wt5 s)) •
            (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
        else 0) +
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
            ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
                (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q))))
        else 0) := by
    rw [← hsplit]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [smul_add, smul_smul]
    · rfl
  have hRHS : L ^ (6 - wt5 r) •
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
            (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
             ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
        else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        L ^ (6 - wt5 r) •
          if p < q ∧ q < s then
            (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
              (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
               ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s)))
          else 0 := by
    simp only [Finset.smul_sum]
  rw [← hRHS, ← hmain]
  calc _ = ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, (wt5 m : A) * (L ^ wt5 m * z m) * (eps5 ![m, r, p, q, s] : A)) •
            (L ^ (wt5 p + wt5 q + wt5 s) •
                (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                 ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
              ((L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 p : A) * z p)) •
                  (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
                   ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) -
                (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 q : A) * z q)) •
                  (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                   ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) +
                (L ^ (wt5 p + wt5 q + wt5 s - 1) * ((wt5 s : A) * z s)) •
                  (dL * ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
                   ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)))))
        else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun s _ => ?_
          split_ifs
          · simp only [smul_add, smul_sub]
            abel
          · rfl
    _ = _ + _ := hcomb
    _ = _ := by rw [phiFormVal_scale_err L z r, add_zero]

end FptGysinBindChart

end

universe u

theorem solution : FptGysinBindChart.GysinBindChartScaleBundle.{u} where
  phiFormVal_scale := FptGysinBindChart.phiFormVal_scale
