-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_pureRing_wedge2
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:59:29.350925+00:00
-- url     : https://prove2.me/submissions/80cac260-c778-4f19-a548-ef53fbad1105

import Definitions.hex_df.hex_3d.Def_HodgeComputerFPT_GlobalOneForm_AlgDefs

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section PureRingWedgeProof

private lemma mvpoly_euler_id {L : Type*} [CommRing L] {d : ℕ} {P : MvPolynomial (Fin 4) L}
    (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j P = (d : MvPolynomial (Fin 4) L) * P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have hwt := hP (MvPolynomial.mem_support_iff.mp he)
  have hsum_e : e 0 + e 1 + e 2 + e 3 = d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hwt
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hwt
  have hmon : ∀ j : Fin 4, MvPolynomial.X j * MvPolynomial.pderiv j (MvPolynomial.monomial e (P.coeff e)) =
      (e j : MvPolynomial (Fin 4) L) * MvPolynomial.monomial e (P.coeff e) := by
    intro j
    rw [MvPolynomial.pderiv_monomial, mul_comm (MvPolynomial.X j)]
    by_cases hj : e j = 0
    · simp [hj]
    · have hsub : e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
        ext i; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
        by_cases hi : j = i
        · subst hi; simp only [↓reduceIte]; omega
        · simp [hi]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hsub,
        ← MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_comm (P.coeff e),
        ← MvPolynomial.C_mul_monomial, map_natCast]
  simp_rw [hmon, ← Finset.sum_mul, Fin.sum_univ_four]
  rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hsum_e]

/-- **5-Line Pure-Module Cancellation Lemma:** In ANY `A`-module `M` over ANY commutative ring `A`,
if `c₁ J₁ + c₂ J₂ + c₃ J₃ = 1` in `A`, `J_u • Δ_v = 0` for `u ≠ v`, and `J₁ • Δ₁ + J₂ • Δ₂ + J₃ • Δ₃ = 0`,
then `Δ₁ = 0 ∧ Δ₂ = 0 ∧ Δ₃ = 0`! -/
private lemma eq_zero_of_unit_combo_orthog {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {c₁ c₂ c₃ J₁ J₂ J₃ : A} (h1 : c₁ * J₁ + c₂ * J₂ + c₃ * J₃ = 1)
    {Δ₁ Δ₂ Δ₃ : M}
    (h12 : J₁ • Δ₂ = 0) (h13 : J₁ • Δ₃ = 0)
    (h21 : J₂ • Δ₁ = 0) (h23 : J₂ • Δ₃ = 0)
    (h31 : J₃ • Δ₁ = 0) (h32 : J₃ • Δ₂ = 0)
    (hsum : J₁ • Δ₁ + J₂ • Δ₂ + J₃ • Δ₃ = 0) :
    Δ₁ = 0 ∧ Δ₂ = 0 ∧ Δ₃ = 0 := by
  have hkill : ∀ (c J : A) (Δ : M), Δ = (c * J) • Δ → (J * J) • Δ = 0 → Δ = 0 := by
    intro c J Δ hself hsq
    calc Δ = (c * J) • Δ := hself
      _ = (c * J) • ((c * J) • Δ) := by conv_lhs => rw [hself]
      _ = ((c * c) * (J * J)) • Δ := by rw [smul_smul]; congr 1; ring
      _ = (c * c) • ((J * J) • Δ) := mul_smul _ _ _
      _ = 0 := by rw [hsq, smul_zero]
  have hd1 : Δ₁ = (c₁ * J₁) • Δ₁ := by
    calc Δ₁ = (1 : A) • Δ₁ := (one_smul A Δ₁).symm
      _ = (c₁ * J₁ + c₂ * J₂ + c₃ * J₃) • Δ₁ := by rw [h1]
      _ = (c₁ * J₁) • Δ₁ + c₂ • (J₂ • Δ₁) + c₃ • (J₃ • Δ₁) := by
            simp only [add_smul, mul_smul]
      _ = (c₁ * J₁) • Δ₁ := by rw [h21, h31, smul_zero, smul_zero, add_zero, add_zero]
  have hd2 : Δ₂ = (c₂ * J₂) • Δ₂ := by
    calc Δ₂ = (1 : A) • Δ₂ := (one_smul A Δ₂).symm
      _ = (c₁ * J₁ + c₂ * J₂ + c₃ * J₃) • Δ₂ := by rw [h1]
      _ = c₁ • (J₁ • Δ₂) + (c₂ * J₂) • Δ₂ + c₃ • (J₃ • Δ₂) := by
            simp only [add_smul, mul_smul]
      _ = (c₂ * J₂) • Δ₂ := by rw [h12, h32, smul_zero, smul_zero, zero_add, add_zero]
  have hd3 : Δ₃ = (c₃ * J₃) • Δ₃ := by
    calc Δ₃ = (1 : A) • Δ₃ := (one_smul A Δ₃).symm
      _ = (c₁ * J₁ + c₂ * J₂ + c₃ * J₃) • Δ₃ := by rw [h1]
      _ = c₁ • (J₁ • Δ₃) + c₂ • (J₂ • Δ₃) + (c₃ * J₃) • Δ₃ := by
            simp only [add_smul, mul_smul]
      _ = (c₃ * J₃) • Δ₃ := by rw [h13, h23, smul_zero, smul_zero, zero_add, zero_add]
  have hsq1 : (J₁ * J₁) • Δ₁ = 0 := by
    have h := congrArg (J₁ • ·) hsum
    rw [smul_zero, smul_add, smul_add, smul_smul, smul_comm J₁ J₂, h12, smul_zero,
      smul_comm J₁ J₃, h13, smul_zero, add_zero, add_zero] at h
    exact h
  have hsq2 : (J₂ * J₂) • Δ₂ = 0 := by
    have h := congrArg (J₂ • ·) hsum
    rw [smul_zero, smul_add, smul_add, smul_comm J₂ J₁, h21, smul_zero, smul_smul,
      smul_comm J₂ J₃, h23, smul_zero, zero_add, add_zero] at h
    exact h
  have hsq3 : (J₃ * J₃) • Δ₃ = 0 := by
    have h := congrArg (J₃ • ·) hsum
    rw [smul_zero, smul_add, smul_add, smul_comm J₃ J₁, h31, smul_zero,
      smul_comm J₃ J₂, h32, smul_zero, smul_smul, zero_add, zero_add] at h
    exact h
  exact ⟨hkill c₁ J₁ Δ₁ hd1 hsq1, hkill c₂ J₂ Δ₂ hd2 hsq2, hkill c₃ J₃ Δ₃ hd3 hsq3⟩

/-- **Exact Pure-Ring 2-Form Wedge Identities (`wedge2_eq_mu_of_unit_jac`):**
Over ANY commutative `K`-algebra `A` (ZERO domain/localization/torsion-freeness assumptions!),
given 1-forms `dt, ω₁, ω₂, ω₃ ∈ Ω¹_{A/K}` satisfying two linear relations with smooth Jacobian
`c₂₃ J₂₃ + c₃₁ J₃₁ + c₁₂ J₁₂ = 1`, defining
`μ := -c₂₃ • (dt ∧ ω₁) - c₃₁ • (dt ∧ ω₂) - c₁₂ • (dt ∧ ω₃) ∈ Ω²_{A/K}`
gives ALL SIX exact wedge products as explicit scalar multiples of `μ`! -/
theorem wedge2_eq_mu_of_unit_jac {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (dt ω₁ ω₂ ω₃ : KaehlerDifferential K A)
    (dtQ dQ₁ dQ₂ dQ₃ dth dh₁ dh₂ dh₃ c₂₃ c₃₁ c₁₂ : A)
    (hQ : dtQ • dt + dQ₁ • ω₁ + dQ₂ • ω₂ + dQ₃ • ω₃ = 0)
    (hh : dth • dt + dh₁ • ω₁ + dh₂ • ω₂ + dh₃ • ω₃ = 0)
    (hunit : c₂₃ * (dQ₂ * dh₃ - dQ₃ * dh₂) + c₃₁ * (dQ₃ * dh₁ - dQ₁ * dh₃) +
      c₁₂ * (dQ₁ * dh₂ - dQ₂ * dh₁) = 1) :
    let J₂₃ := dQ₂ * dh₃ - dQ₃ * dh₂
    let J₃₁ := dQ₃ * dh₁ - dQ₁ * dh₃
    let J₁₂ := dQ₁ * dh₂ - dQ₂ * dh₁
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι ω₁)) - c₃₁ • (ι dt * ι ω₂) - c₁₂ • (ι dt * ι ω₃)
    ι dt * ι ω₁ = -(J₂₃ • μ) ∧
    ι dt * ι ω₂ = -(J₃₁ • μ) ∧
    ι dt * ι ω₃ = -(J₁₂ • μ) ∧
    ι ω₂ * ι ω₃ = -((dtQ * dh₁ - dth * dQ₁) • μ) ∧
    ι ω₃ * ι ω₁ = -((dtQ * dh₂ - dth * dQ₂) • μ) ∧
    ι ω₁ * ι ω₂ = -((dtQ * dh₃ - dth * dQ₃) • μ) := by
  intro J₂₃ J₃₁ J₁₂ ι μ
  have hsq : ∀ x : KaehlerDifferential K A, ι x * ι x = 0 := fun x => ExteriorAlgebra.ι_sq_zero x
  have hanti : ∀ x y : KaehlerDifferential K A, ι x * ι y = -(ι y * ι x) := fun x y => by
    have h := ExteriorAlgebra.ι_sq_zero (R := A) (x + y)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  -- Step 1: Wedge `hQ, hh` on the left with `ι dt`:
  have hdtQ : dQ₁ • (ι dt * ι ω₁) + dQ₂ • (ι dt * ι ω₂) + dQ₃ • (ι dt * ι ω₃) = 0 := by
    have h := congrArg (fun v => ι dt * ι v) hQ
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq dt, smul_zero, zero_add] at h
    exact h
  have hdth : dh₁ • (ι dt * ι ω₁) + dh₂ • (ι dt * ι ω₂) + dh₃ • (ι dt * ι ω₃) = 0 := by
    have h := congrArg (fun v => ι dt * ι v) hh
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq dt, smul_zero, zero_add] at h
    exact h
  have hrel_12 : J₂₃ • (ι dt * ι ω₂) = J₃₁ • (ι dt * ι ω₁) := by
    have h := congrArg₂ (· - ·) (congrArg (dh₃ • ·) hdtQ) (congrArg (dQ₃ • ·) hdth)
    simp only [smul_zero, sub_self, smul_add, smul_smul] at h
    have hcomb : J₂₃ • (ι dt * ι ω₂) - J₃₁ • (ι dt * ι ω₁) =
        ((dh₃ * dQ₁) • (ι dt * ι ω₁) + (dh₃ * dQ₂) • (ι dt * ι ω₂) + (dh₃ * dQ₃) • (ι dt * ι ω₃)) -
        ((dQ₃ * dh₁) • (ι dt * ι ω₁) + (dQ₃ * dh₂) • (ι dt * ι ω₂) + (dQ₃ * dh₃) • (ι dt * ι ω₃)) := by
      dsimp only [J₂₃, J₃₁]
      module
    exact sub_eq_zero.mp (hcomb.trans h)
  have hrel_13 : J₂₃ • (ι dt * ι ω₃) = J₁₂ • (ι dt * ι ω₁) := by
    have h := congrArg₂ (· - ·) (congrArg (dQ₂ • ·) hdth) (congrArg (dh₂ • ·) hdtQ)
    simp only [smul_zero, sub_self, smul_add, smul_smul] at h
    have hcomb : J₂₃ • (ι dt * ι ω₃) - J₁₂ • (ι dt * ι ω₁) =
        ((dQ₂ * dh₁) • (ι dt * ι ω₁) + (dQ₂ * dh₂) • (ι dt * ι ω₂) + (dQ₂ * dh₃) • (ι dt * ι ω₃)) -
        ((dh₂ * dQ₁) • (ι dt * ι ω₁) + (dh₂ * dQ₂) • (ι dt * ι ω₂) + (dh₂ * dQ₃) • (ι dt * ι ω₃)) := by
      dsimp only [J₂₃, J₁₂]
      module
    exact sub_eq_zero.mp (hcomb.trans h)
  have hrel_23 : J₃₁ • (ι dt * ι ω₃) = J₁₂ • (ι dt * ι ω₂) := by
    have h := congrArg₂ (· - ·) (congrArg (dh₁ • ·) hdtQ) (congrArg (dQ₁ • ·) hdth)
    simp only [smul_zero, sub_self, smul_add, smul_smul] at h
    have hcomb : J₁₂ • (ι dt * ι ω₂) - J₃₁ • (ι dt * ι ω₃) =
        ((dQ₁ * dh₁) • (ι dt * ι ω₁) + (dQ₁ * dh₂) • (ι dt * ι ω₂) + (dQ₁ * dh₃) • (ι dt * ι ω₃)) -
        ((dh₁ * dQ₁) • (ι dt * ι ω₁) + (dh₁ * dQ₂) • (ι dt * ι ω₂) + (dh₁ * dQ₃) • (ι dt * ι ω₃)) := by
      dsimp only [J₃₁, J₁₂]
      module
    have h' := neg_eq_zero.mpr (hcomb.trans (by
      have := congrArg Neg.neg h; simpa [neg_sub] using this))
    exact (sub_eq_zero.mp (neg_eq_zero.mp h')).symm
  have hdt1 : ι dt * ι ω₁ = -(J₂₃ • μ) := by
    have hJ : J₂₃ • μ = -((c₂₃ * J₂₃ + c₃₁ * J₃₁ + c₁₂ * J₁₂) • (ι dt * ι ω₁)) := by
      dsimp only [μ]
      simp only [smul_sub, smul_neg, smul_comm J₂₃ c₂₃, smul_comm J₂₃ c₃₁, smul_comm J₂₃ c₁₂,
        hrel_12, hrel_13, smul_smul, add_smul, neg_add]
      abel
    rw [hJ, hunit, one_smul, neg_neg]
  have hdt2 : ι dt * ι ω₂ = -(J₃₁ • μ) := by
    have hJ : J₃₁ • μ = -((c₂₃ * J₂₃ + c₃₁ * J₃₁ + c₁₂ * J₁₂) • (ι dt * ι ω₂)) := by
      dsimp only [μ]
      simp only [smul_sub, smul_neg, smul_comm J₃₁ c₂₃, smul_comm J₃₁ c₃₁, smul_comm J₃₁ c₁₂,
        ← hrel_12, hrel_23, smul_smul, add_smul, neg_add]
      abel
    rw [hJ, hunit, one_smul, neg_neg]
  have hdt3 : ι dt * ι ω₃ = -(J₁₂ • μ) := by
    have hJ : J₁₂ • μ = -((c₂₃ * J₂₃ + c₃₁ * J₃₁ + c₁₂ * J₁₂) • (ι dt * ι ω₃)) := by
      dsimp only [μ]
      simp only [smul_sub, smul_neg, smul_comm J₁₂ c₂₃, smul_comm J₁₂ c₃₁, smul_comm J₁₂ c₁₂,
        ← hrel_13, ← hrel_23, smul_smul, add_smul, neg_add]
      abel
    rw [hJ, hunit, one_smul, neg_neg]
  -- Step 2: Define `Δ₁, Δ₂, Δ₃` and prove the 6 cross-relations `J_u • Δ_v = 0` (`u ≠ v`) + sum `= 0`!
  let c₁ := dtQ * dh₁ - dth * dQ₁
  let c₂ := dtQ * dh₂ - dth * dQ₂
  let c₃ := dtQ * dh₃ - dth * dQ₃
  let Δ₁ := ι ω₂ * ι ω₃ + c₁ • μ
  let Δ₂ := ι ω₃ * ι ω₁ + c₂ • μ
  let Δ₃ := ι ω₁ * ι ω₂ + c₃ • μ
  have hω1Q : -(dtQ • (ι dt * ι ω₁)) + dQ₂ • (ι ω₁ * ι ω₂) - dQ₃ • (ι ω₃ * ι ω₁) = 0 := by
    have h := congrArg (fun v => ι ω₁ * ι v) hQ
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq ω₁, smul_zero, add_zero] at h
    rw [hanti ω₁ dt, hanti ω₁ ω₃, smul_neg, smul_neg] at h
    simpa [sub_eq_add_neg, add_assoc] using h
  have hω1h : -(dth • (ι dt * ι ω₁)) + dh₂ • (ι ω₁ * ι ω₂) - dh₃ • (ι ω₃ * ι ω₁) = 0 := by
    have h := congrArg (fun v => ι ω₁ * ι v) hh
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq ω₁, smul_zero, add_zero] at h
    rw [hanti ω₁ dt, hanti ω₁ ω₃, smul_neg, smul_neg] at h
    simpa [sub_eq_add_neg, add_assoc] using h
  have hω2Q : -(dtQ • (ι dt * ι ω₂)) + dQ₃ • (ι ω₂ * ι ω₃) - dQ₁ • (ι ω₁ * ι ω₂) = 0 := by
    have h := congrArg (fun v => ι ω₂ * ι v) hQ
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq ω₂, smul_zero, add_zero] at h
    rw [hanti ω₂ dt, hanti ω₂ ω₁, smul_neg, smul_neg] at h
    rw [← h]; abel
  have hω2h : -(dth • (ι dt * ι ω₂)) + dh₃ • (ι ω₂ * ι ω₃) - dh₁ • (ι ω₁ * ι ω₂) = 0 := by
    have h := congrArg (fun v => ι ω₂ * ι v) hh
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq ω₂, smul_zero, add_zero] at h
    rw [hanti ω₂ dt, hanti ω₂ ω₁, smul_neg, smul_neg] at h
    rw [← h]; abel
  have hω3Q : -(dtQ • (ι dt * ι ω₃)) + dQ₁ • (ι ω₃ * ι ω₁) - dQ₂ • (ι ω₂ * ι ω₃) = 0 := by
    have h := congrArg (fun v => ι ω₃ * ι v) hQ
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq ω₃, smul_zero, add_zero] at h
    rw [hanti ω₃ dt, hanti ω₃ ω₂, smul_neg, smul_neg] at h
    rw [← h]; abel
  have hω3h : -(dth • (ι dt * ι ω₃)) + dh₁ • (ι ω₃ * ι ω₁) - dh₂ • (ι ω₂ * ι ω₃) = 0 := by
    have h := congrArg (fun v => ι ω₃ * ι v) hh
    simp only [map_zero, mul_zero, map_add, map_smul, mul_add, Algebra.mul_smul_comm, hsq ω₃, smul_zero, add_zero] at h
    rw [hanti ω₃ dt, hanti ω₃ ω₂, smul_neg, smul_neg] at h
    rw [← h]; abel
  have h23_Δ3 : J₂₃ • Δ₃ = 0 := by
    have h := congrArg₂ (· - ·) (congrArg (dh₃ • ·) hω1Q) (congrArg (dQ₃ • ·) hω1h)
    simp only [smul_zero, sub_self, smul_sub, smul_add, smul_neg, smul_smul, hdt1, neg_neg] at h
    have hcomb : J₂₃ • Δ₃ =
        ((dh₃ * (dtQ * J₂₃)) • μ + (dh₃ * dQ₂) • (ι ω₁ * ι ω₂) - (dh₃ * dQ₃) • (ι ω₃ * ι ω₁)) -
        ((dQ₃ * (dth * J₂₃)) • μ + (dQ₃ * dh₂) • (ι ω₁ * ι ω₂) - (dQ₃ * dh₃) • (ι ω₃ * ι ω₁)) := by
      dsimp only [Δ₃, J₂₃, c₃]
      rw [smul_add, smul_smul,
        show (dQ₂ * dh₃ - dQ₃ * dh₂) * (dtQ * dh₃ - dth * dQ₃) =
          dh₃ * (dtQ * (dQ₂ * dh₃ - dQ₃ * dh₂)) - dQ₃ * (dth * (dQ₂ * dh₃ - dQ₃ * dh₂)) by ring]
      simp only [sub_smul, mul_comm dh₃ dQ₂, mul_comm dh₃ dQ₃]
      abel
    exact hcomb.trans h
  have h23_Δ2 : J₂₃ • Δ₂ = 0 := by
    have h := congrArg₂ (· - ·) (congrArg (dQ₂ • ·) hω1h) (congrArg (dh₂ • ·) hω1Q)
    simp only [smul_zero, sub_self, smul_sub, smul_add, smul_neg, smul_smul, hdt1, neg_neg] at h
    have hneg := congrArg Neg.neg h
    rw [neg_zero] at hneg
    have hcomb' : J₂₃ • Δ₂ = -(((dQ₂ * (dth * J₂₃)) • μ + (dQ₂ * dh₂) • (ι ω₁ * ι ω₂) - (dQ₂ * dh₃) • (ι ω₃ * ι ω₁)) -
        ((dh₂ * (dtQ * J₂₃)) • μ + (dh₂ * dQ₂) • (ι ω₁ * ι ω₂) - (dh₂ * dQ₃) • (ι ω₃ * ι ω₁))) := by
      dsimp only [Δ₂, J₂₃, c₂]
      rw [smul_add, smul_smul,
        show (dQ₂ * dh₃ - dQ₃ * dh₂) * (dtQ * dh₂ - dth * dQ₂) =
          dh₂ * (dtQ * (dQ₂ * dh₃ - dQ₃ * dh₂)) - dQ₂ * (dth * (dQ₂ * dh₃ - dQ₃ * dh₂)) by ring]
      simp only [sub_smul, mul_comm dh₂ dQ₂, mul_comm dh₂ dQ₃]
      abel
    exact hcomb'.trans hneg
  have h31_Δ1 : J₃₁ • Δ₁ = 0 := by
    have h := congrArg₂ (· - ·) (congrArg (dh₁ • ·) hω2Q) (congrArg (dQ₁ • ·) hω2h)
    simp only [smul_zero, sub_self, smul_sub, smul_add, smul_neg, smul_smul, hdt2, neg_neg] at h
    have hcomb : J₃₁ • Δ₁ =
        ((dh₁ * (dtQ * J₃₁)) • μ + (dh₁ * dQ₃) • (ι ω₂ * ι ω₃) - (dh₁ * dQ₁) • (ι ω₁ * ι ω₂)) -
        ((dQ₁ * (dth * J₃₁)) • μ + (dQ₁ * dh₃) • (ι ω₂ * ι ω₃) - (dQ₁ * dh₁) • (ι ω₁ * ι ω₂)) := by
      dsimp only [Δ₁, J₃₁, c₁]
      rw [smul_add, smul_smul,
        show (dQ₃ * dh₁ - dQ₁ * dh₃) * (dtQ * dh₁ - dth * dQ₁) =
          dh₁ * (dtQ * (dQ₃ * dh₁ - dQ₁ * dh₃)) - dQ₁ * (dth * (dQ₃ * dh₁ - dQ₁ * dh₃)) by ring]
      simp only [sub_smul, mul_comm dh₁ dQ₃, mul_comm dh₁ dQ₁]
      abel
    exact hcomb.trans h
  have h31_Δ3 : J₃₁ • Δ₃ = 0 := by
    have h := congrArg₂ (· - ·) (congrArg (dh₃ • ·) hω2Q) (congrArg (dQ₃ • ·) hω2h)
    simp only [smul_zero, sub_self, smul_sub, smul_add, smul_neg, smul_smul, hdt2, neg_neg] at h
    have hcomb : J₃₁ • Δ₃ =
        ((dh₃ * (dtQ * J₃₁)) • μ + (dh₃ * dQ₃) • (ι ω₂ * ι ω₃) - (dh₃ * dQ₁) • (ι ω₁ * ι ω₂)) -
        ((dQ₃ * (dth * J₃₁)) • μ + (dQ₃ * dh₃) • (ι ω₂ * ι ω₃) - (dQ₃ * dh₁) • (ι ω₁ * ι ω₂)) := by
      dsimp only [Δ₃, J₃₁, c₃]
      rw [smul_add, smul_smul,
        show (dQ₃ * dh₁ - dQ₁ * dh₃) * (dtQ * dh₃ - dth * dQ₃) =
          dh₃ * (dtQ * (dQ₃ * dh₁ - dQ₁ * dh₃)) - dQ₃ * (dth * (dQ₃ * dh₁ - dQ₁ * dh₃)) by ring]
      simp only [sub_smul, mul_comm dh₃ dQ₃, mul_comm dh₃ dQ₁]
      abel
    exact hcomb.trans h
  have h12_Δ2 : J₁₂ • Δ₂ = 0 := by
    have h := congrArg₂ (· - ·) (congrArg (dh₂ • ·) hω3Q) (congrArg (dQ₂ • ·) hω3h)
    simp only [smul_zero, sub_self, smul_sub, smul_add, smul_neg, smul_smul, hdt3, neg_neg] at h
    have hcomb : J₁₂ • Δ₂ =
        ((dh₂ * (dtQ * J₁₂)) • μ + (dh₂ * dQ₁) • (ι ω₃ * ι ω₁) - (dh₂ * dQ₂) • (ι ω₂ * ι ω₃)) -
        ((dQ₂ * (dth * J₁₂)) • μ + (dQ₂ * dh₁) • (ι ω₃ * ι ω₁) - (dQ₂ * dh₂) • (ι ω₂ * ι ω₃)) := by
      dsimp only [Δ₂, J₁₂, c₂]
      rw [smul_add, smul_smul,
        show (dQ₁ * dh₂ - dQ₂ * dh₁) * (dtQ * dh₂ - dth * dQ₂) =
          dh₂ * (dtQ * (dQ₁ * dh₂ - dQ₂ * dh₁)) - dQ₂ * (dth * (dQ₁ * dh₂ - dQ₂ * dh₁)) by ring]
      simp only [sub_smul, mul_comm dh₂ dQ₁, mul_comm dh₂ dQ₂]
      abel
    exact hcomb.trans h
  have h12_Δ1 : J₁₂ • Δ₁ = 0 := by
    have h := congrArg₂ (· - ·) (congrArg (dh₁ • ·) hω3Q) (congrArg (dQ₁ • ·) hω3h)
    simp only [smul_zero, sub_self, smul_sub, smul_add, smul_neg, smul_smul, hdt3, neg_neg] at h
    have hcomb : J₁₂ • Δ₁ =
        ((dh₁ * (dtQ * J₁₂)) • μ + (dh₁ * dQ₁) • (ι ω₃ * ι ω₁) - (dh₁ * dQ₂) • (ι ω₂ * ι ω₃)) -
        ((dQ₁ * (dth * J₁₂)) • μ + (dQ₁ * dh₁) • (ι ω₃ * ι ω₁) - (dQ₁ * dh₂) • (ι ω₂ * ι ω₃)) := by
      dsimp only [Δ₁, J₁₂, c₁]
      rw [smul_add, smul_smul,
        show (dQ₁ * dh₂ - dQ₂ * dh₁) * (dtQ * dh₁ - dth * dQ₁) =
          dh₁ * (dtQ * (dQ₁ * dh₂ - dQ₂ * dh₁)) - dQ₁ * (dth * (dQ₁ * dh₂ - dQ₂ * dh₁)) by ring]
      simp only [sub_smul, mul_comm dh₁ dQ₁, mul_comm dh₁ dQ₂]
      abel
    exact hcomb.trans h
  -- Step 3: `ι(hQ) * ι(hh) = 0` yields `J₂₃ • Δ₁ + J₃₁ • Δ₂ + J₁₂ • Δ₃ = 0`!
  have hsum : J₂₃ • Δ₁ + J₃₁ • Δ₂ + J₁₂ • Δ₃ = 0 := by
    have hprod : ι (dtQ • dt + dQ₁ • ω₁ + dQ₂ • ω₂ + dQ₃ • ω₃) *
        ι (dth • dt + dh₁ • ω₁ + dh₂ • ω₂ + dh₃ • ω₃) = 0 := by
      rw [hQ, map_zero, zero_mul]
    simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      hsq dt, hsq ω₁, hsq ω₂, hsq ω₃, smul_zero, add_zero, zero_add] at hprod
    rw [hanti ω₁ dt, hanti ω₂ dt, hanti ω₃ dt, hanti ω₂ ω₁, hanti ω₃ ω₂, hanti ω₁ ω₃] at hprod
    simp only [smul_neg, hdt1, hdt2, hdt3, neg_neg] at hprod
    have hcoeff0 : c₁ * J₂₃ + c₂ * J₃₁ + c₃ * J₁₂ = 0 := by dsimp only [c₁, c₂, c₃, J₂₃, J₃₁, J₁₂]; ring
    have hrel_sum : J₂₃ • (ι ω₂ * ι ω₃) + J₃₁ • (ι ω₃ * ι ω₁) + J₁₂ • (ι ω₁ * ι ω₂) = 0 := by
      have hre : J₂₃ • (ι ω₂ * ι ω₃) + J₃₁ • (ι ω₃ * ι ω₁) + J₁₂ • (ι ω₁ * ι ω₂) =
          -(c₁ * J₂₃ + c₂ * J₃₁ + c₃ * J₁₂) • μ +
          (J₂₃ • (ι ω₂ * ι ω₃) + J₃₁ • (ι ω₃ * ι ω₁) + J₁₂ • (ι ω₁ * ι ω₂)) := by
        rw [hcoeff0, neg_zero, zero_smul, zero_add]
      rw [hre, ← hprod]
      dsimp only [c₁, c₂, c₃, J₂₃, J₃₁, J₁₂]
      module
    calc J₂₃ • Δ₁ + J₃₁ • Δ₂ + J₁₂ • Δ₃
        = (J₂₃ • (ι ω₂ * ι ω₃) + J₃₁ • (ι ω₃ * ι ω₁) + J₁₂ • (ι ω₁ * ι ω₂)) +
            (c₁ * J₂₃ + c₂ * J₃₁ + c₃ * J₁₂) • μ := by
          dsimp only [Δ₁, Δ₂, Δ₃]
          module
      _ = 0 := by rw [hrel_sum, hcoeff0, zero_smul, add_zero]
  obtain ⟨hΔ1, hΔ2, hΔ3⟩ := eq_zero_of_unit_combo_orthog hunit h23_Δ2 h23_Δ3 h31_Δ1 h31_Δ3 h12_Δ1 h12_Δ2 hsum
  exact ⟨hdt1, hdt2, hdt3, eq_neg_of_add_eq_zero_left hΔ1, eq_neg_of_add_eq_zero_left hΔ2,
    eq_neg_of_add_eq_zero_left hΔ3⟩

/-- **Euler Reduction of Smoothness Certificate to 3 Affine Jacobian Minors:**
On any commutative `L`-algebra `A` where `Q₂(z) = 0`, `h(z) = 0`, and `z k = 1`, if `(X k)^N`
lies in the smoothness ideal `(Q₂, h, all 2×2 minors)` of homogeneous `Q₂` (deg 2) and `h` (deg 3),
then `1` is an `A`-linear combination of the 3 minors on the 3 remaining coordinates
`(i₁, i₂, i₃) = (k.succAbove 0, k.succAbove 1, k.succAbove 2)`! -/
theorem exists_unit_jac23_combo_of_smooth_curve {L A : Type*} [CommRing L] [CommRing A] [Algebra L A]
    {Q₂ h : MvPolynomial (Fin 4) L} (hQ₂ : Q₂.IsHomogeneous 2) (hh : h.IsHomogeneous 3)
    (k : Fin 4) (z : Fin 4 → A) (hzk : z k = 1)
    (hQ₂z : MvPolynomial.aeval z Q₂ = 0) (hhz : MvPolynomial.aeval z h = 0)
    (hSmooth : ∃ N : ℕ, (MvPolynomial.X k : MvPolynomial (Fin 4) L) ^ N ∈
      Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
        MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
        MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h)) :
    let dQ : Fin 4 → A := fun j => MvPolynomial.aeval z (MvPolynomial.pderiv j Q₂)
    let dh : Fin 4 → A := fun j => MvPolynomial.aeval z (MvPolynomial.pderiv j h)
    let i₁ := k.succAbove 0
    let i₂ := k.succAbove 1
    let i₃ := k.succAbove 2
    ∃ c₂₃ c₃₁ c₁₂ : A,
      c₂₃ * (dQ i₂ * dh i₃ - dQ i₃ * dh i₂) +
      c₃₁ * (dQ i₃ * dh i₁ - dQ i₁ * dh i₃) +
      c₁₂ * (dQ i₁ * dh i₂ - dQ i₂ * dh i₁) = 1 := by
  intro dQ dh i₁ i₂ i₃
  let J23 : A := dQ i₂ * dh i₃ - dQ i₃ * dh i₂
  let J31 : A := dQ i₃ * dh i₁ - dQ i₁ * dh i₃
  let J12 : A := dQ i₁ * dh i₂ - dQ i₂ * dh i₁
  let I3 : Ideal A := Ideal.span ({J23, J31, J12} : Set A)
  -- Euler relations at `z` with `z k = 1`:
  have heuler_sum : ∀ f : Fin 4 → A, ∑ j : Fin 4, f j = f k + f i₁ + f i₂ + f i₃ := fun f => by
    have hsplit := Fin.sum_univ_succAbove f k
    rw [Fin.sum_univ_three] at hsplit
    rw [hsplit]; ring
  have hQ_eul : dQ k = -(z i₁ * dQ i₁ + z i₂ * dQ i₂ + z i₃ * dQ i₃) := by
    have he := congrArg (MvPolynomial.aeval z) (mvpoly_euler_id hQ₂)
    rw [map_sum, map_mul, hQ₂z, mul_zero] at he
    simp only [map_mul, MvPolynomial.aeval_X] at he
    rw [heuler_sum, hzk, one_mul] at he
    linear_combination he
  have hh_eul : dh k = -(z i₁ * dh i₁ + z i₂ * dh i₂ + z i₃ * dh i₃) := by
    have he := congrArg (MvPolynomial.aeval z) (mvpoly_euler_id hh)
    rw [map_sum, map_mul, hhz, mul_zero] at he
    simp only [map_mul, MvPolynomial.aeval_X] at he
    rw [heuler_sum, hzk, one_mul] at he
    linear_combination he
  -- Every minor `dQ a * dh b - dQ b * dh a` lies in `I3`:
  have hJ23_mem : J23 ∈ I3 := Ideal.subset_span (Set.mem_insert _ _)
  have hJ31_mem : J31 ∈ I3 := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hJ12_mem : J12 ∈ I3 := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hJ_mem : ∀ a b : Fin 4, dQ a * dh b - dQ b * dh a ∈ I3 := by
    have hcase : ∀ j : Fin 4, j = k ∨ j = i₁ ∨ j = i₂ ∨ j = i₃ := fun j => by
      by_cases hjk : j = k
      · exact Or.inl hjk
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjk
        fin_cases t
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hki1 : dQ k * dh i₁ - dQ i₁ * dh k ∈ I3 := by
      rw [show dQ k * dh i₁ - dQ i₁ * dh k = z i₂ * J12 - z i₃ * J31 by
        rw [hQ_eul, hh_eul]; dsimp only [J12, J31]; ring]
      exact Ideal.sub_mem I3 (Ideal.mul_mem_left I3 _ hJ12_mem) (Ideal.mul_mem_left I3 _ hJ31_mem)
    have hki2 : dQ k * dh i₂ - dQ i₂ * dh k ∈ I3 := by
      rw [show dQ k * dh i₂ - dQ i₂ * dh k = z i₃ * J23 - z i₁ * J12 by
        rw [hQ_eul, hh_eul]; dsimp only [J23, J12]; ring]
      exact Ideal.sub_mem I3 (Ideal.mul_mem_left I3 _ hJ23_mem) (Ideal.mul_mem_left I3 _ hJ12_mem)
    have hki3 : dQ k * dh i₃ - dQ i₃ * dh k ∈ I3 := by
      rw [show dQ k * dh i₃ - dQ i₃ * dh k = z i₁ * J31 - z i₂ * J23 by
        rw [hQ_eul, hh_eul]; dsimp only [J31, J23]; ring]
      exact Ideal.sub_mem I3 (Ideal.mul_mem_left I3 _ hJ31_mem) (Ideal.mul_mem_left I3 _ hJ23_mem)
    have hneg : ∀ {u v : Fin 4}, dQ u * dh v - dQ v * dh u ∈ I3 → dQ v * dh u - dQ u * dh v ∈ I3 := by
      intro u v hmem
      rw [show dQ v * dh u - dQ u * dh v = -(dQ u * dh v - dQ v * dh u) by ring]
      exact I3.neg_mem hmem
    intro a b
    rcases hcase a with rfl | rfl | rfl | rfl <;> rcases hcase b with rfl | rfl | rfl | rfl
    · simp
    · exact hki1
    · exact hki2
    · exact hki3
    · exact hneg hki1
    · simp
    · exact hJ12_mem
    · exact hneg hJ31_mem
    · exact hneg hki2
    · exact hneg hJ12_mem
    · simp
    · exact hJ23_mem
    · exact hneg hki3
    · exact hJ31_mem
    · exact hneg hJ23_mem
    · simp
  -- Evaluate `(X k)^N ∈ I_sm` via `MvPolynomial.aeval z` to get `1 ∈ I3`!
  obtain ⟨N, hN⟩ := hSmooth
  have h1_mem : (1 : A) ∈ I3 := by
    have hle : Ideal.map (MvPolynomial.aeval z).toRingHom
        (Ideal.span ({Q₂, h} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
          MvPolynomial.pderiv ab.1 Q₂ * MvPolynomial.pderiv ab.2 h -
          MvPolynomial.pderiv ab.2 Q₂ * MvPolynomial.pderiv ab.1 h)) ≤ I3 := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨p, hp, rfl⟩
      rcases hp with (rfl | rfl) | ⟨⟨a, b⟩, rfl⟩
      · simp [hQ₂z]
      · simp [hhz]
      · change MvPolynomial.aeval z (MvPolynomial.pderiv a Q₂ * MvPolynomial.pderiv b h -
            MvPolynomial.pderiv b Q₂ * MvPolynomial.pderiv a h) ∈ I3
        rw [map_sub, map_mul, map_mul]
        exact hJ_mem a b
    have hpow := hle (Ideal.mem_map_of_mem (MvPolynomial.aeval z).toRingHom hN)
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, MvPolynomial.aeval_X, hzk, one_pow] using hpow
  rw [Ideal.mem_span_insert] at h1_mem
  obtain ⟨c₂₃, y, hy, h1eq⟩ := h1_mem
  rw [Ideal.mem_span_pair] at hy
  obtain ⟨c₃₁, c₁₂, rfl⟩ := hy
  exact ⟨c₂₃, c₃₁, c₁₂, by linear_combination -h1eq⟩

end PureRingWedgeProof

end FptGlobalOneForm

end

universe u

theorem solution : FptGlobalOneForm.PureRingWedgeBundle.{u} where
  wedge2_eq_mu_of_unit_jac := fun {_ _} _ _ _ dt ω₁ ω₂ ω₃ dtQ dQ₁ dQ₂ dQ₃ dth dh₁ dh₂ dh₃ c₂₃ c₃₁ c₁₂ hQ hh hunit =>
    FptGlobalOneForm.wedge2_eq_mu_of_unit_jac dt ω₁ ω₂ ω₃ dtQ dQ₁ dQ₂ dQ₃ dth dh₁ dh₂ dh₃ c₂₃ c₃₁ c₁₂ hQ hh hunit
  exists_unit_jac23_combo_of_smooth_curve := fun {_ _} _ _ _ {_ _} hQ₂ hh k z hzk hQ₂z hhz hSmooth =>
    FptGlobalOneForm.exists_unit_jac23_combo_of_smooth_curve hQ₂ hh k z hzk hQ₂z hhz hSmooth
