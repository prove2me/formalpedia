-- Prove2me | solution 1 for ExplicitSuperadd.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:05:09.966509+00:00
-- url     : https://prove2.me/submissions/2b200192-f830-41f4-915f-e3e6957f99ca

import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
import Theorems.hex_25.hex_9e.Thm_ExplicitSuperadd_lemma_6

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open ExplicitSuperadd
open Matrix

namespace P3

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma trace_sq_eq (W : Matrix κ κ ℂ) (hW : W.IsHermitian) :
    (W * W).trace.re = ∑ I, ∑ J, ‖W I J‖ ^ 2 := by
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  have h : W J I = star (W I J) := (hW.apply J I).symm
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma hsNorm_sq (W : Matrix κ κ ℂ) : hsNorm W ^ 2 = ∑ I, ∑ J, ‖W I J‖ ^ 2 := by
  unfold hsNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ => by positivity)]

lemma entry_bound (W : Matrix κ κ ℂ) (hW : W.IsHermitian) (I J : κ) (hIJ : I ≠ J) :
    2 * ‖W I J‖ ^ 2 ≤ ∑ I', ∑ J', ‖W I' J'‖ ^ 2 := by
  have hsym : ‖W J I‖ = ‖W I J‖ := by
    rw [← hW.apply J I, norm_star]
  have h1 : ‖W I J‖ ^ 2 ≤ ∑ J', ‖W I J'‖ ^ 2 :=
    Finset.single_le_sum (f := fun J' => ‖W I J'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ J)
  have h2 : ‖W J I‖ ^ 2 ≤ ∑ J', ‖W J J'‖ ^ 2 :=
    Finset.single_le_sum (f := fun J' => ‖W J J'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ I)
  have h3 : ∑ I' ∈ ({I, J} : Finset κ), ∑ J', ‖W I' J'‖ ^ 2 ≤ ∑ I', ∑ J', ‖W I' J'‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  rw [Finset.sum_pair hIJ] at h3
  rw [hsym] at h2
  linarith

/-- The number of matrices in `W_k`. -/
lemma card_Wset (C1 : ℝ) (X : ℤ) (hX1 : 1 ≤ X)
    (hX : ∀ W ∈ Wset κ C1, ∀ I J, ‖W I J‖ < X) :
    ∃ hfin : (Wset κ C1).Finite,
      (hfin.toFinset.card : ℝ) ≤ (2 * (X : ℝ)) ^ (Fintype.card κ * (Fintype.card κ - 1)) := by
  classical
  set e := Fintype.equivFin κ with he
  set P := ((Finset.univ : Finset κ).offDiag) with hP
  set Φ : Matrix κ κ ℂ → (P → ℤ) := fun W p =>
    if e p.1.1 < e p.1.2 then ⌊(W p.1.1 p.1.2).re⌋ else ⌊(W p.1.2 p.1.1).im⌋ with hΦ
  set T : Finset (P → ℤ) := Fintype.piFinset (fun _ : P => Finset.Ico (-X) X) with hT
  have hint : ∀ W ∈ Wset κ C1, ∀ I J, (W I J).re = ⌊(W I J).re⌋ ∧ (W I J).im = ⌊(W I J).im⌋ := by
    intro W hW I J
    obtain ⟨a, b, hab⟩ := hW.2.2.1 I J
    rw [hab]
    simp
  have hrange : ∀ W ∈ Wset κ C1, ∀ I J, -X < ⌊(W I J).re⌋ ∧ ⌊(W I J).re⌋ < X ∧
      -X < ⌊(W I J).im⌋ ∧ ⌊(W I J).im⌋ < X := by
    intro W hW I J
    have hb := hX W hW I J
    have hre : |(W I J).re| < X := lt_of_le_of_lt (Complex.abs_re_le_norm _) hb
    have him : |(W I J).im| < X := lt_of_le_of_lt (Complex.abs_im_le_norm _) hb
    obtain ⟨h1, h2⟩ := hint W hW I J
    rw [abs_lt] at hre him
    rw [h1] at hre; rw [h2] at him
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [exact_mod_cast hre.1; exact_mod_cast hre.2; exact_mod_cast him.1;
      exact_mod_cast him.2]
  have hmaps : ∀ W ∈ Wset κ C1, Φ W ∈ T := by
    intro W hW
    rw [hT, Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_Ico]
    simp only [hΦ]
    split_ifs
    · exact ⟨(hrange W hW _ _).1.le, (hrange W hW _ _).2.1⟩
    · exact ⟨(hrange W hW _ _).2.2.1.le, (hrange W hW _ _).2.2.2⟩
  have hinj : Set.InjOn Φ (Wset κ C1) := by
    intro W hW W' hW' hΦW
    have key : ∀ I J, e I < e J → W I J = W' I J := by
      intro I J hlt
      have hne : I ≠ J := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have hp : (I, J) ∈ P := by rw [hP, Finset.mem_offDiag]; exact ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
      have hq : (J, I) ∈ P := by rw [hP, Finset.mem_offDiag]; exact ⟨Finset.mem_univ _, Finset.mem_univ _, hne.symm⟩
      have e1 := congrFun hΦW ⟨(I, J), hp⟩
      have e2 := congrFun hΦW ⟨(J, I), hq⟩
      simp only [hΦ, if_pos hlt] at e1
      simp only [hΦ, if_neg (not_lt.mpr hlt.le)] at e2
      apply Complex.ext
      · rw [(hint W hW I J).1, (hint W' hW' I J).1, e1]
      · rw [(hint W hW I J).2, (hint W' hW' I J).2, e2]
    funext I J
    rcases lt_trichotomy (e I) (e J) with h | h | h
    · exact key I J h
    · have : I = J := e.injective h
      subst this
      rw [hW.2.1 I, hW'.2.1 I]
    · rw [← hW.1.apply I J, ← hW'.1.apply I J, key J I h]
  have hfin : (Wset κ C1).Finite := by
    apply Set.Finite.of_finite_image _ hinj
    apply Set.Finite.subset (T.finite_toSet)
    rintro _ ⟨W, hW, rfl⟩
    exact Finset.mem_coe.mpr (hmaps W hW)
  refine ⟨hfin, ?_⟩
  have hcard : hfin.toFinset.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn Φ
    · intro W hW
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hW ⊢
      exact hmaps W hW
    · intro W hW W' hW' h
      exact hinj (by simpa using hW) (by simpa using hW') h
  have hTcard : T.card = ((2 * X).toNat) ^ (Fintype.card κ * (Fintype.card κ - 1)) := by
    rw [hT, Fintype.card_piFinset, Finset.prod_const, Int.card_Ico, Finset.card_univ]
    congr 1
    · congr 1; ring
    · rw [Fintype.card_coe, hP, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  have h2X : (((2 * X).toNat : ℕ) : ℝ) = 2 * (X : ℝ) := by
    have : (0 : ℤ) ≤ 2 * X := by omega
    rw [show (((2 * X).toNat : ℕ) : ℝ) = (((2 * X).toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg this]
    push_cast; ring
  calc (hfin.toFinset.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ = (2 * (X : ℝ)) ^ (Fintype.card κ * (Fintype.card κ - 1)) := by
      rw [hTcard, Nat.cast_pow, h2X]

end P3

/-- Proposition 3, arXiv:2609.26743v2, Supplement p. 7 (PDF 12).
For any `r ≥ 1`, `M ≥ 2` and `L ≥ 1`, assume `C₁ > 2`, `C₂ > √C₁ Δ_r` with `Δ_r = √((M+9)^r − M^r)`,
and `Q = 2^q > B_L = (4M − 1)^{4L} + 1`. Set `k = M^r`, `n = Q^{2r}`, `U_I = T_{i_1} ⊗ ⋯ ⊗ T_{i_r}`
(`I ∈ [M]^r`) and `F = ∑_{V ∈ W_k} (A(V)/(C₂k))^{2L}`. Then
`Tr F / n ≤ (2⌈√C₁ k⌉)^{k(k−1)} ((√C₁ Δ_r / C₂)^{2L} + (B_L/Q) (√(C₁ k(k−1)) / C₂)^{2L})` (54). -/
theorem solution (M q r L : ℕ) (hr : 1 ≤ r) (hM : 2 ≤ M) (hL : 1 ≤ L)
    (C1 C2 : ℝ) (hC1 : 2 < C1) (hC2 : Real.sqrt C1 * DeltaR M r < C2)
    (hQ : BL M L < 2 ^ q) :
    (Fop (Uadd (2 ^ q) M r) C1 C2 L).trace.re / ((2 : ℝ) ^ q) ^ (2 * r) ≤
      (2 * (⌈Real.sqrt C1 * (M : ℝ) ^ r⌉ : ℝ)) ^ (M ^ r * (M ^ r - 1)) *
        ((Real.sqrt C1 * DeltaR M r / C2) ^ (2 * L) +
          (BL M L : ℝ) / (2 : ℝ) ^ q *
            (Real.sqrt (C1 * ((M : ℝ) ^ r * ((M : ℝ) ^ r - 1))) / C2) ^ (2 * L)) := by
  classical
  have hk : Fintype.card (Fin r → Fin M) = M ^ r := by simp
  have hkR : (Fintype.card (Fin r → Fin M) : ℝ) = (M : ℝ) ^ r := by rw [hk]; push_cast; ring
  set x : ℝ := Real.sqrt C1 * (M : ℝ) ^ r with hxdef
  set X : ℤ := ⌈x⌉ with hXdef
  have hC1pos : 0 < C1 := by linarith
  have hΔ0 : 0 ≤ DeltaR M r := Real.sqrt_nonneg _
  have hC2pos : 0 < C2 := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) hΔ0) hC2
  have hMr : (1 : ℝ) ≤ (M : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M))
  have hxpos : 0 < x := mul_pos (Real.sqrt_pos.mpr hC1pos) (by linarith)
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Int.one_le_ceil_iff.mpr hxpos
  have hx2 : x ^ 2 = C1 * ((M : ℝ) ^ r) ^ 2 := by rw [hxdef, mul_pow, Real.sq_sqrt hC1pos.le]
  have hentry : ∀ W ∈ Wset (Fin r → Fin M) C1, ∀ I J, ‖W I J‖ < X := by
    intro W hW I J
    have hXx : x ≤ (X : ℝ) := Int.le_ceil x
    by_cases hIJ : I = J
    · subst hIJ; rw [hW.2.1 I, norm_zero]; linarith
    · have h1 := P3.entry_bound W hW.1 I J hIJ
      rw [← P3.trace_sq_eq W hW.1] at h1
      have h2 := hW.2.2.2.2
      rw [hkR] at h2
      have h3 : ‖W I J‖ ^ 2 < x ^ 2 := by
        rw [hx2]
        have : 0 < C1 * ((M : ℝ) ^ r) ^ 2 := by positivity
        linarith
      have h4 : ‖W I J‖ < x := lt_of_pow_lt_pow_left₀ 2 hxpos.le h3
      linarith
  obtain ⟨hfin, hcardW⟩ := P3.card_Wset C1 X hX1 hentry
  rw [hk] at hcardW
  set c : ℝ := C2 * (Fintype.card (Fin r → Fin M) : ℝ) with hcdef
  set B : ℝ := (BL M L : ℝ) / (2 : ℝ) ^ q with hBdef
  set kk : ℝ := (M : ℝ) ^ r * ((M : ℝ) ^ r - 1) with hkkdef
  have hkk0 : 0 ≤ kk := by rw [hkkdef]; apply mul_nonneg <;> linarith
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  set bound : ℝ := (Real.sqrt C1 * DeltaR M r / C2) ^ (2 * L) +
    B * (Real.sqrt (C1 * kk) / C2) ^ (2 * L) with hbound
  have hbound0 : 0 ≤ bound := by rw [hbound]; positivity
  have hnpos : (0 : ℝ) < ((2 : ℝ) ^ q) ^ (2 * r) := by positivity
  have hterm : ∀ V ∈ hfin.toFinset,
      ((((c : ℝ) : ℂ)⁻¹ • opA (Uadd (2 ^ q) M r) V) ^ (2 * L)).trace.re /
        ((2 : ℝ) ^ q) ^ (2 * r) ≤ bound := by
    intro V hV
    have hVW : V ∈ Wset (Fin r → Fin M) C1 := hfin.mem_toFinset.mp hV
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, mul_div_assoc]
    have h6 := lemma_6 M q r L hM hr hL hQ V ⟨hVW.1, hVW.2.1⟩
    have hs : hsNorm V ^ 2 ≤ C1 * ((M : ℝ) ^ r) ^ 2 := by
      rw [P3.hsNorm_sq, ← P3.trace_sq_eq V hVW.1]
      have := hVW.2.2.2.2
      rw [hkR] at this
      exact this
    have hs' : hsNorm V ^ (2 * L) ≤ (C1 * ((M : ℝ) ^ r) ^ 2) ^ L := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hs L
    have hcpos : 0 < c := by rw [hcdef, hkR]; positivity
    have hA0 : 0 ≤ DeltaR M r ^ (2 * L) + B * kk ^ L := by positivity
    calc c⁻¹ ^ (2 * L) * (((opA (Uadd (2 ^ q) M r) V) ^ (2 * L)).trace.re / ((2 : ℝ) ^ q) ^ (2 * r))
        ≤ c⁻¹ ^ (2 * L) * ((DeltaR M r ^ (2 * L) + B * kk ^ L) * hsNorm V ^ (2 * L)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ c⁻¹ ^ (2 * L) * ((DeltaR M r ^ (2 * L) + B * kk ^ L) * (C1 * ((M : ℝ) ^ r) ^ 2) ^ L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hs' hA0
      _ = bound := by
          rw [hbound, hcdef, hkR]
          have e1 : (Real.sqrt C1 * DeltaR M r / C2) ^ (2 * L) = (C1 * DeltaR M r ^ 2 / C2 ^ 2) ^ L := by
            rw [pow_mul, div_pow, mul_pow, Real.sq_sqrt hC1pos.le]
          have e2 : (Real.sqrt (C1 * kk) / C2) ^ (2 * L) = (C1 * kk / C2 ^ 2) ^ L := by
            rw [pow_mul, div_pow, Real.sq_sqrt (mul_nonneg hC1pos.le hkk0)]
          rw [e1, e2, pow_mul (DeltaR M r)]
          have hM0 : (M : ℝ) ^ r ≠ 0 := by positivity
          have e3 : (C2 * (M : ℝ) ^ r)⁻¹ ^ (2 * L) = (((C2 * (M : ℝ) ^ r) ^ 2)⁻¹) ^ L := by
            rw [pow_mul, inv_pow]
          rw [e3]
          have hC2ne : C2 ≠ 0 := hC2pos.ne'
          have f1 : ((C2 * (M : ℝ) ^ r) ^ 2)⁻¹ * DeltaR M r ^ 2 * (C1 * ((M : ℝ) ^ r) ^ 2) =
              C1 * DeltaR M r ^ 2 / C2 ^ 2 := by field_simp
          have f2 : ((C2 * (M : ℝ) ^ r) ^ 2)⁻¹ * kk * (C1 * ((M : ℝ) ^ r) ^ 2) =
              C1 * kk / C2 ^ 2 := by field_simp
          rw [← f1, ← f2]
          ring_nf
  unfold Fop
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  calc ∑ V ∈ hfin.toFinset, ((((c : ℝ) : ℂ)⁻¹ • opA (Uadd (2 ^ q) M r) V) ^ (2 * L)).trace.re /
        ((2 : ℝ) ^ q) ^ (2 * r)
      ≤ ∑ _V ∈ hfin.toFinset, bound := Finset.sum_le_sum hterm
    _ = (hfin.toFinset.card : ℝ) * bound := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (X : ℝ)) ^ (M ^ r * (M ^ r - 1)) * bound :=
        mul_le_mul_of_nonneg_right hcardW hbound0
