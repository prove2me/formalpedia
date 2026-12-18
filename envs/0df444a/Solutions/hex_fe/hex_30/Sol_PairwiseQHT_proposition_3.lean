-- Prove2me | solution 1 for PairwiseQHT.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:38:33.403934+00:00
-- url     : https://prove2.me/submissions/52e9eee2-2307-4704-9c32-5f77d98afedd

import Mathlib
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors
import Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop

open scoped ComplexOrder

open PairwiseQHT

namespace PQ3

open QAlgorithms.Papers.Independent.Next46.P02

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

noncomputable def trc (T : H →L[ℂ] H) : ℂ := LinearMap.trace ℂ H (T : H →ₗ[ℂ] H)

lemma bot_eq (T : H →L[ℂ] H) : basisOperatorTrace T = trc T := by
  haveI : Finite (basisIndex ℂ H) :=
    (referenceBasis (F := ℂ) (H := H)).orthonormal.linearIndependent.finite
  letI : Fintype (basisIndex ℂ H) := Fintype.ofFinite _
  unfold basisOperatorTrace trc
  rw [tsum_fintype, LinearMap.trace_eq_sum_inner _ ((referenceBasis (F := ℂ) (H := H)).toOrthonormalBasis)]
  apply Finset.sum_congr rfl
  intro i _
  simp [basisDiagonal, HilbertBasis.coe_toOrthonormalBasis]

lemma tr_eq (T : H →L[ℂ] H) : tr T = trc T := bot_eq T

lemma hs_eq (A B : H →L[ℂ] H) :
    hilbertSchmidtInner A B = trc (ContinuousLinearMap.adjoint A * B) := bot_eq _

lemma trc_mul_comm (A B : H →L[ℂ] H) : trc (A * B) = trc (B * A) := by
  unfold trc
  rw [ContinuousLinearMap.coe_mul, ContinuousLinearMap.coe_mul]
  exact LinearMap.trace_mul_comm ℂ _ _

lemma trc_add (A B : H →L[ℂ] H) : trc (A + B) = trc A + trc B := by
  unfold trc; rw [ContinuousLinearMap.coe_add, map_add]

lemma trc_sub (A B : H →L[ℂ] H) : trc (A - B) = trc A - trc B := by
  unfold trc; rw [ContinuousLinearMap.coe_sub, map_sub]

lemma trc_zero : trc (0 : H →L[ℂ] H) = 0 := by
  unfold trc; simp

lemma trc_sum_basis (T : H →L[ℂ] H) :
    trc T = ∑ i, inner ℂ ((stdOrthonormalBasis ℂ H) i) (T ((stdOrthonormalBasis ℂ H) i)) := by
  unfold trc
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H)]
  rfl

lemma trc_adj_self (A : H →L[ℂ] H) :
    trc (ContinuousLinearMap.adjoint A * A) =
      ((∑ i, ‖A ((stdOrthonormalBasis ℂ H) i)‖ ^ 2 : ℝ) : ℂ) := by
  rw [trc_sum_basis]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  first | rfl | norm_cast | simp

lemma trc_adj_self_eq_zero (A : H →L[ℂ] H) (h : trc (ContinuousLinearMap.adjoint A * A) = 0) :
    A = 0 := by
  rw [trc_adj_self] at h
  have h' : ∑ i, ‖A ((stdOrthonormalBasis ℂ H) i)‖ ^ 2 = 0 := by exact_mod_cast h
  have hz : ∀ i, A ((stdOrthonormalBasis ℂ H) i) = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖A ((stdOrthonormalBasis ℂ H) j)‖)).1 h' i
      (Finset.mem_univ _)
    simpa using this
  apply ContinuousLinearMap.ext
  intro v
  rw [← (stdOrthonormalBasis ℂ H).sum_repr v]
  simp [map_sum, map_smul, hz]

lemma trc_adjoint (T : H →L[ℂ] H) : trc (ContinuousLinearMap.adjoint T) = star (trc T) := by
  rw [trc_sum_basis, trc_sum_basis, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl


local notation "adj" => ContinuousLinearMap.adjoint

noncomputable def hs (A B : H →L[ℂ] H) : ℂ := trc (adj A * B)

lemma hs_add_right (A B C : H →L[ℂ] H) : hs A (B + C) = hs A B + hs A C := by
  unfold hs; rw [mul_add, trc_add]

lemma hs_sub_right (A B C : H →L[ℂ] H) : hs A (B - C) = hs A B - hs A C := by
  unfold hs; rw [mul_sub, trc_sub]

lemma hs_add_left (A B C : H →L[ℂ] H) : hs (A + B) C = hs A C + hs B C := by
  unfold hs; rw [map_add, add_mul, trc_add]

lemma hs_sub_left (A B C : H →L[ℂ] H) : hs (A - B) C = hs A C - hs B C := by
  unfold hs; rw [map_sub, sub_mul, trc_sub]

lemma hs_zero_left (B : H →L[ℂ] H) : hs 0 B = 0 := by
  unfold hs; simp [trc_zero]

lemma hs_zero_right (A : H →L[ℂ] H) : hs A 0 = 0 := by
  unfold hs; simp [trc_zero]

lemma hs_conj (A B : H →L[ℂ] H) : hs B A = star (hs A B) := by
  unfold hs
  have e : adj (adj A * B) = adj B * A := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
    rfl
  rw [← trc_adjoint, e]

lemma hs_self (A : H →L[ℂ] H) : hs A A = ((∑ i, ‖A ((stdOrthonormalBasis ℂ H) i)‖ ^ 2 : ℝ) : ℂ) :=
  trc_adj_self A

lemma hs_self_re_nonneg (A : H →L[ℂ] H) : 0 ≤ (hs A A).re := by
  rw [hs_self, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

lemma hs_self_im (A : H →L[ℂ] H) : (hs A A).im = 0 := by
  rw [hs_self, Complex.ofReal_im]

lemma hs_self_eq_zero (A : H →L[ℂ] H) (h : (hs A A).re = 0) : A = 0 := by
  apply trc_adj_self_eq_zero
  have := hs_self_im A
  have h2 : hs A A = 0 := Complex.ext h this
  exact h2

lemma hs_le (P Q : H →L[ℂ] H) : 2 * (hs P Q).re ≤ (hs P P).re + (hs Q Q).re := by
  have h := hs_self_re_nonneg (P - Q)
  rw [hs_sub_left, hs_sub_right, hs_sub_right] at h
  have hc : (hs Q P).re = (hs P Q).re := by rw [hs_conj]; simp
  simp only [Complex.sub_re] at h
  linarith

lemma trc_pos_re_nonneg (P : H →L[ℂ] H) (hP : 0 ≤ P) : 0 ≤ (trc P).re := by
  rw [trc_sum_basis, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive P).1 hP
  have := hpos.re_inner_nonneg_right ((stdOrthonormalBasis ℂ H) i)
  exact this

lemma trc_mul_pos_re_nonneg (A K : H →L[ℂ] H) (hA : 0 ≤ A) (hK : 0 ≤ K) :
    0 ≤ (trc (A * K)).re := by
  have hsa : IsSelfAdjoint (CFC.sqrt A) := (CFC.sqrt_nonneg A).isSelfAdjoint
  have e : A * K = CFC.sqrt A * (CFC.sqrt A * K) := by
    rw [← mul_assoc, CFC.sqrt_mul_sqrt_self A hA]
  rw [e, trc_mul_comm, mul_assoc]
  apply trc_pos_re_nonneg
  rw [← mul_assoc]
  exact hsa.conjugate_nonneg hK


lemma adj_mul (A B : H →L[ℂ] H) : adj (A * B) = adj B * adj A := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
  rfl

lemma adj_sa {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) : adj A = A := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact hA

lemma hs_mul_left (a W B : H →L[ℂ] H) (ha : IsSelfAdjoint a) :
    hs (a * W) B = hs W (a * B) := by
  unfold hs
  rw [adj_mul, adj_sa ha, mul_assoc]

lemma hs_mul_right_cyc (W b C : H →L[ℂ] H) (hb : IsSelfAdjoint b) :
    hs (W * b) C = hs W (C * b) := by
  unfold hs
  rw [adj_mul, adj_sa hb, mul_assoc, trc_mul_comm, mul_assoc]

lemma S_selfadj (X Y A B : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    hs (X * A + A * Y) B = hs A (X * B + B * Y) := by
  rw [hs_add_left, hs_add_right, hs_mul_left X A B hX, hs_mul_right_cyc A Y B hY]

lemma ker_orth (X Y W : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hW : X * W + W * Y = 0) : hs W (CFC.sqrt X * CFC.sqrt Y) = 0 := by
  set a := CFC.sqrt X with ha
  set b := CFC.sqrt Y with hb
  have haS : IsSelfAdjoint a := (CFC.sqrt_nonneg X).isSelfAdjoint
  have hbS : IsSelfAdjoint b := (CFC.sqrt_nonneg Y).isSelfAdjoint
  have haa : a * a = X := CFC.sqrt_mul_sqrt_self X hX
  have hbb : b * b = Y := CFC.sqrt_mul_sqrt_self Y hY
  have h1 : hs W (X * W) = hs (a * W) (a * W) := by
    rw [hs_mul_left a W (a * W) haS, ← mul_assoc, haa]
  have h2 : hs W (W * Y) = hs (W * b) (W * b) := by
    rw [hs_mul_right_cyc W b (W * b) hbS, mul_assoc, hbb]
  have h0 : hs W (X * W) + hs W (W * Y) = 0 := by
    rw [← hs_add_right, hW, hs_zero_right]
  rw [h1, h2] at h0
  have r0 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.zero_re] at r0
  have p1 := hs_self_re_nonneg (a * W)
  have p2 := hs_self_re_nonneg (W * b)
  have z1 : a * W = 0 := hs_self_eq_zero _ (by linarith)
  rw [← hs_mul_left a W b haS, z1, hs_zero_left]

lemma K_nonneg (Pm : H →L[ℂ] H) (hPm : 0 ≤ Pm) (hPm1 : 0 ≤ 1 - Pm) : 0 ≤ Pm - Pm * Pm := by
  set r := CFC.sqrt Pm with hr
  have hrS : IsSelfAdjoint r := (CFC.sqrt_nonneg Pm).isSelfAdjoint
  have hrr : r * r = Pm := CFC.sqrt_mul_sqrt_self Pm hPm
  have e : Pm - Pm * Pm = r * (1 - Pm) * r := by
    rw [← hrr]; noncomm_ring
  rw [e]
  exact hrS.conjugate_nonneg hPm1


lemma Q1_eq (Y Pm b : H →L[ℂ] H) (hPmS : IsSelfAdjoint Pm) (hbS : IsSelfAdjoint b)
    (hbb : b * b = Y) : hs (Pm * b) (Pm * b) = trc (Y * (Pm * Pm)) := by
  unfold hs
  rw [adj_mul, adj_sa hbS, adj_sa hPmS]
  rw [show b * Pm * (Pm * b) = b * (Pm * Pm * b) by noncomm_ring, trc_mul_comm,
    show Pm * Pm * b * b = Pm * Pm * (b * b) by noncomm_ring, hbb, trc_mul_comm]

lemma Q2_eq (X Pm a : H →L[ℂ] H) (hPmS : IsSelfAdjoint Pm) (haS : IsSelfAdjoint a)
    (haa : a * a = X) : hs (a * (1 - Pm)) (a * (1 - Pm)) = trc (X * ((1 - Pm) * (1 - Pm))) := by
  have h1S : IsSelfAdjoint (1 - Pm) := (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hPmS
  unfold hs
  rw [adj_mul, adj_sa h1S, adj_sa haS]
  rw [show (1 - Pm) * a * (a * (1 - Pm)) = (1 - Pm) * ((a * a) * (1 - Pm)) by noncomm_ring, haa,
    trc_mul_comm, mul_assoc]

lemma main_ineq (X Y W Pm : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hPm : 0 ≤ Pm)
    (hPm1 : 0 ≤ 1 - Pm) (hW : X * W + W * Y = CFC.sqrt X * CFC.sqrt Y) :
    (hs W (CFC.sqrt X * CFC.sqrt Y)).re ≤ (trc (X * (1 - Pm))).re + (trc (Y * Pm)).re := by
  set a := CFC.sqrt X with ha
  set b := CFC.sqrt Y with hb
  have haS : IsSelfAdjoint a := (CFC.sqrt_nonneg X).isSelfAdjoint
  have hbS : IsSelfAdjoint b := (CFC.sqrt_nonneg Y).isSelfAdjoint
  have haa : a * a = X := CFC.sqrt_mul_sqrt_self X hX
  have hbb : b * b = Y := CFC.sqrt_mul_sqrt_self Y hY
  have hPmS : IsSelfAdjoint Pm := hPm.isSelfAdjoint
  have hsplit : a * b = a * (Pm * b) + a * (1 - Pm) * b := by noncomm_ring
  have e1 : hs W (a * b) = hs (a * W) (Pm * b) + hs (W * b) (a * (1 - Pm)) := by
    rw [hsplit, hs_add_right, hs_mul_left a W (Pm * b) haS, hs_mul_right_cyc W b _ hbS]
  have e2 : hs W (a * b) = hs (a * W) (a * W) + hs (W * b) (W * b) := by
    rw [← hW, hs_add_right, hs_mul_left a W (a * W) haS, ← mul_assoc, haa,
      hs_mul_right_cyc W b (W * b) hbS, mul_assoc, hbb]
  have l1 := hs_le (a * W) (Pm * b)
  have l2 := hs_le (W * b) (a * (1 - Pm))
  have q1 := Q1_eq Y Pm b hPmS hbS hbb
  have q2 := Q2_eq X Pm a hPmS haS haa
  have r1 := congrArg Complex.re e1
  have r2 := congrArg Complex.re e2
  simp only [Complex.add_re] at r1 r2
  rw [q1] at l1
  rw [q2] at l2
  have hK := K_nonneg Pm hPm hPm1
  have k1 := trc_mul_pos_re_nonneg Y (Pm - Pm * Pm) hY hK
  have k2 := trc_mul_pos_re_nonneg X (Pm - Pm * Pm) hX hK
  have t1 : trc (Y * (Pm - Pm * Pm)) = trc (Y * Pm) - trc (Y * (Pm * Pm)) := by
    rw [mul_sub, trc_sub]
  have t2 : trc (X * (Pm - Pm * Pm)) = trc (X * (1 - Pm)) - trc (X * ((1 - Pm) * (1 - Pm))) := by
    rw [← trc_sub, ← mul_sub]
    congr 2
    noncomm_ring
  rw [t1, Complex.sub_re] at k1
  rw [t2, Complex.sub_re] at k2
  linarith


lemma sylv_apply (X Y W : H →L[ℂ] H) : sylv X Y W = X * W + W * Y := rfl

theorem main (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y) : harm X Y ≤ errBin X Y := by
  have hXS : IsSelfAdjoint X := hX.isSelfAdjoint
  have hYS : IsSelfAdjoint Y := hY.isSelfAdjoint
  set Z := CFC.sqrt X * CFC.sqrt Y with hZ
  have hSa : ∀ A B, hs (sylv X Y A) B = hs A (sylv X Y B) := by
    intro A B; rw [sylv_apply, sylv_apply]; exact S_selfadj X Y A B hXS hYS
  have hne : Nonempty {M : Fin 2 → H →L[ℂ] H // IsPOVM M} := by
    refine ⟨⟨![1, 0], ?_, ?_⟩⟩
    · intro i; fin_cases i
      · exact zero_le_one
      · exact le_refl 0
    · simp [Fin.sum_univ_two]
  unfold errBin errOpt
  apply le_ciInf
  rintro ⟨M, hMnn, hMsum⟩
  have hsum : M 0 + M 1 = 1 := by simpa [Fin.sum_univ_two] using hMsum
  have hM1 : 1 - M 0 = M 1 := by rw [← hsum]; abel
  have hM0 : 1 - M 1 = M 0 := by rw [← hsum]; abel
  have herr : errOf ![X, Y] M = (trc (X * (1 - M 0))).re + (trc (Y * M 0)).re := by
    unfold errOf
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, tr_eq, hM0]
  show harm X Y ≤ errOf ![X, Y] M
  rw [herr]
  have hPm1 : 0 ≤ 1 - M 0 := by rw [hM1]; exact hMnn 1
  have hE0 : 0 ≤ (trc (X * (1 - M 0))).re + (trc (Y * M 0)).re := by
    have := trc_mul_pos_re_nonneg X (1 - M 0) hX hPm1
    have := trc_mul_pos_re_nonneg Y (M 0) hY (hMnn 0)
    linarith
  unfold harm
  rw [hs_eq]
  show (hs Z (pinv (sylv X Y) Z)).re ≤ _
  unfold pinv
  split_ifs with hex
  · set T' := Classical.choose hex with hT'
    have hMP := Classical.choose_spec hex
    rw [← hT'] at hMP
    obtain ⟨hP1, _, hP3, _⟩ := hMP
    have hP3' : ∀ U W, hs (sylv X Y (T' U)) W = hs U (sylv X Y (T' W)) := by
      intro U W
      have := hP3 U W
      rw [hs_eq, hs_eq] at this
      exact this
    have hSTS : ∀ A, sylv X Y (T' (sylv X Y A)) = sylv X Y A := by
      intro A
      have := congrArg (fun L => L A) hP1
      simpa using this
    set V := Z - sylv X Y (T' Z) with hV
    have horth : ∀ A, hs (sylv X Y A) V = 0 := by
      intro A
      rw [hV, hs_sub_right, ← hP3', hSTS, sub_self]
    have hSV : sylv X Y V = 0 := by
      apply hs_self_eq_zero
      rw [hSa, hs_conj, horth]
      simp
    have hVZ : hs V Z = 0 := by
      apply ker_orth X Y V hX hY
      rw [← sylv_apply]; exact hSV
    have hVV : V = 0 := by
      apply hs_self_eq_zero
      have : hs V V = hs V Z - hs V (sylv X Y (T' Z)) := by
        conv_lhs => rw [hV]
        rw [hs_sub_right]
      rw [this, hVZ, hs_conj, horth]
      simp
    have hW0 : sylv X Y (T' Z) = Z := by
      have := hVV; rw [hV, sub_eq_zero] at this; exact this.symm
    have hharm : (hs Z (T' Z)).re = (hs (T' Z) Z).re := by
      rw [hs_conj]; simp
    rw [hharm]
    apply main_ineq X Y (T' Z) (M 0) hX hY (hMnn 0) hPm1
    rw [← sylv_apply, hW0]
  · rw [LinearMap.zero_apply, hs_zero_right, Complex.zero_re]
    exact hE0

end PQ3

/-- Lee–Lami, arXiv:2609.28440v1, Proposition 3 (link to binary errors), p. 4: for positive
`X, Y` on a finite-dimensional complex Hilbert space,
`⟨X^{1/2}Y^{1/2}, (L_X + R_Y)^{-1}(X^{1/2}Y^{1/2})⟩ ≤ Err★(X, Y)`, the inverse taken on the
range (Moore–Penrose). -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (X Y : H →L[ℂ] H) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    harm X Y ≤ errBin X Y :=
  PQ3.main X Y hX hY
