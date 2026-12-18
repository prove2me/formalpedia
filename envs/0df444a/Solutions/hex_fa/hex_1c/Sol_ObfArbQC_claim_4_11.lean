-- Prove2me | solution 1 for ObfArbQC.claim_4_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:32:55.710396+00:00
-- url     : https://prove2.me/submissions/e10a4bf9-dc68-4a0e-a6e7-9a92437a4bba

import Mathlib
import Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

open ObfArbQC
open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

namespace Claim412Aux

/-- The custom operator norm is the operator norm of the associated continuous linear map. -/
lemma opNorm_eq {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) :
    opNorm A = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ := by
  rw [← ContinuousLinearMap.sSup_unitClosedBall_eq_norm]
  unfold opNorm
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨WithLp.toLp 2 v, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]; exact hv
    · rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq]; rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨WithLp.ofLp x, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq] at hx; exact hx
    · have hx' : x = WithLp.toLp 2 (WithLp.ofLp x) := rfl
      rw [hx', Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq]; rfl

lemma opNorm_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op ι) : 0 ≤ opNorm A := by
  rw [opNorm_eq]; exact norm_nonneg _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

lemma norm_proj_le {p : E →L[ℂ] E} (hps : star p = p) (hpp : p * p = p) : ‖p‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := p)
  rw [hps, hpp] at h
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg p]

lemma norm_unitary_le {v : E →L[ℂ] E} (hv : star v * v = 1) : ‖v‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := v)
  rw [hv] at h
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg v]


lemma cstar_core [Nontrivial E] (v p : E →L[ℂ] E) (hvv : star v * v = 1) (hps : star p = p)
    (hpp : p * p = p) (δ : ℝ) (hvp : ‖v * p - p‖ ≤ δ) (hδ0 : 0 ≤ δ) (hδ2 : δ < 1 / 2) :
    ∃ w : E →L[ℂ] E, star w * w = 1 ∧ ‖v - w‖ ≤ 4 * δ ∧ w * p = p := by
  set q : E →L[ℂ] E := 1 - p with hq
  have hqs : star q = q := by
    rw [hq, star_sub (1 : E →L[ℂ] E) p, star_one, hps]
  have hqq : q * q = q := by rw [hq, sub_mul, mul_sub, mul_sub, hpp]; simp
  have hpq : p * q = 0 := by rw [hq, mul_sub, hpp]; simp
  have hqp : q * p = 0 := by rw [hq, sub_mul, hpp]; simp
  have hpqs : p + q = 1 := by rw [hq]; abel
  have hpn : ‖p‖ ≤ 1 := norm_proj_le hps hpp
  have hqn : ‖q‖ ≤ 1 := norm_proj_le hqs hqq
  have hvn : ‖v‖ ≤ 1 := norm_unitary_le hvv
  have hvsn : ‖star v‖ ≤ 1 := (norm_star v).trans_le hvn
  -- the off-diagonal blocks of `v` are small
  have h1 : ‖p * v * q‖ ≤ δ := by
    have e1 : star (p * v * q) = q * (star v * (p - v * p)) := by
      have e1a : star (p * v * q) = q * (star v * p) := by
        rw [star_mul, star_mul, hps, hqs]
      rw [e1a, mul_sub (star v), ← mul_assoc (star v) v p, hvv, one_mul, mul_sub q, hqp, sub_zero]
    rw [← norm_star (p * v * q), e1]
    calc ‖q * (star v * (p - v * p))‖ ≤ ‖q‖ * (‖star v‖ * ‖p - v * p‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 * δ) := by
          rw [norm_sub_rev] at *
          gcongr
      _ = δ := by ring
  have h2 : ‖q * v * p‖ ≤ δ := by
    have e2 : q * v * p = q * (v * p - p) := by rw [mul_sub, hqp, sub_zero, mul_assoc]
    rw [e2]
    calc ‖q * (v * p - p)‖ ≤ ‖q‖ * ‖v * p - p‖ := norm_mul_le _ _
      _ ≤ 1 * δ := by gcongr
      _ = δ := by ring
  have h3 : ‖p * v * p - p‖ ≤ δ := by
    have e3 : p * v * p - p = p * (v * p - p) := by rw [mul_sub, hpp, mul_assoc]
    rw [e3]
    calc ‖p * (v * p - p)‖ ≤ ‖p‖ * ‖v * p - p‖ := norm_mul_le _ _
      _ ≤ 1 * δ := by gcongr
      _ = δ := by ring
  -- the block-diagonal part `a = p + q v q`
  set a : E →L[ℂ] E := p + q * v * q with ha
  have hva : ‖v - a‖ ≤ 3 * δ := by
    have e4 : v - a = (p * v * p - p) + p * v * q + q * v * p := by
      have hv' : v = (p + q) * v * (p + q) := by rw [hpqs, one_mul, mul_one]
      conv_lhs => rw [hv']
      rw [ha]
      simp only [add_mul, mul_add]
      abel
    rw [e4]
    calc ‖(p * v * p - p) + p * v * q + q * v * p‖
        ≤ ‖p * v * p - p‖ + ‖p * v * q‖ + ‖q * v * p‖ := norm_add₃_le
      _ ≤ δ + δ + δ := by gcongr
      _ = 3 * δ := by ring
  have hap : a * p = p := by rw [ha, add_mul, hpp, mul_assoc, hqp, mul_zero, add_zero]
  have han : ‖a‖ ≤ 2 := by
    calc ‖a‖ ≤ ‖p‖ + ‖q * v * q‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
          gcongr
          calc ‖q * v * q‖ ≤ ‖q * v‖ * ‖q‖ := norm_mul_le _ _
            _ ≤ (‖q‖ * ‖v‖) * ‖q‖ := by gcongr; exact norm_mul_le _ _
            _ ≤ (1 * 1) * 1 := by gcongr
            _ = 1 := by ring
      _ = 2 := by norm_num
  -- `a* a = 1 - e` with `e = (p v q)* (p v q)`
  set e : E →L[ℂ] E := star (p * v * q) * (p * v * q) with he
  have he' : e = q * star v * p * v * q := by
    rw [he, star_mul, star_mul, hps, hqs]
    simp only [mul_assoc]
    rw [← mul_assoc p p, hpp]
  have hsa : star a * a = 1 - e := by
    rw [he', ha, star_add p (q * v * q), star_mul (q * v) q, star_mul q v, hps, hqs]
    have hsum : q * star v * q * v * q + q * star v * p * v * q = q := by
      calc q * star v * q * v * q + q * star v * p * v * q = q * star v * (q + p) * v * q := by
            simp only [mul_add, add_mul]
        _ = q * (star v * v) * q := by rw [add_comm q p, hpqs, mul_one, mul_assoc q (star v) v]
        _ = q := by rw [hvv, mul_one, hqq]
    have hqvq : q * star v * q * v * q = q - q * star v * p * v * q := eq_sub_of_add_eq hsum
    calc (p + q * (star v * q)) * (p + q * v * q)
        = p * p + p * q * v * q + q * star v * (q * p) + q * star v * (q * q) * v * q := by
          simp only [add_mul, mul_add, mul_assoc]; abel
      _ = p + q - q * star v * p * v * q := by
          rw [hpp, hpq, hqp, hqq, hqvq]; simp only [zero_mul, mul_zero, add_zero]; abel
      _ = 1 - q * star v * p * v * q := by rw [hpqs]
  have hen : ‖e‖ ≤ δ ^ 2 := by
    have h0 : ‖e‖ = ‖p * v * q‖ * ‖p * v * q‖ := by
      rw [he]; exact CStarRing.norm_star_mul_self
    rw [h0, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hep : e * p = 0 := by
    rw [he']; simp only [mul_assoc]; rw [hqp]; simp
  -- spectrum of `x = a* a`
  set x : E →L[ℂ] E := star a * a with hx
  have hxsa : IsSelfAdjoint x := IsSelfAdjoint.star_mul_self a
  have hspec : ∀ y ∈ spectrum ℝ x, 3 / 4 ≤ y := by
    intro y hy
    have hy' : 1 - y ∈ spectrum ℝ e := by
      have h0 : x = algebraMap ℝ _ 1 - e := by rw [hsa, map_one]
      rw [h0, ← spectrum.singleton_sub_eq] at hy
      obtain ⟨u, hu, z, hz, rfl⟩ := hy
      simp only [Set.mem_singleton_iff] at hu
      subst hu
      simpa using hz
    have hn := spectrum.norm_le_norm_of_mem hy'
    rw [Real.norm_eq_abs] at hn
    have : δ ^ 2 ≤ 1 / 4 := by nlinarith
    have := abs_le.1 (hn.trans (hen.trans this))
    linarith [this.1, this.2]
  have hpos : ∀ y ∈ spectrum ℝ x, 0 < y := fun y hy => by linarith [hspec y hy]
  -- the correction `c = x^{-1/2}`
  set g : ℝ → ℝ := fun y => (Real.sqrt y)⁻¹ with hg
  set h : ℝ → ℝ := fun y => -(Real.sqrt y * (1 + Real.sqrt y))⁻¹ with hh
  have hgc : ContinuousOn g (spectrum ℝ x) :=
    ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn
      (fun y hy => (Real.sqrt_pos.2 (hpos y hy)).ne')
  have hhc : ContinuousOn h (spectrum ℝ x) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ ?_)
    · exact Real.continuous_sqrt.continuousOn.mul
        (continuousOn_const.add Real.continuous_sqrt.continuousOn)
    · intro y hy
      have := Real.sqrt_pos.2 (hpos y hy)
      positivity
  set c := cfc g x with hc
  have hcsa : IsSelfAdjoint c := IsSelfAdjoint.cfc
  have hcxc : c * x * c = 1 := by
    have e5 : cfc (fun y => g y * y * g y) x = c * x * c := by
      rw [cfc_mul (fun y => g y * y) g x (hgc.mul continuousOn_id) hgc,
        cfc_mul g (fun y => y) x hgc continuousOn_id, cfc_id' ℝ x]
    rw [← e5]
    rw [cfc_congr (g := fun _ => (1 : ℝ))]
    · exact cfc_const_one ℝ x
    · intro y hy
      have hy0 := hpos y hy
      have hs := Real.sqrt_pos.2 hy0
      simp only [hg]
      field_simp
      rw [Real.sq_sqrt hy0.le]
  have hc1 : c - 1 = cfc h x * (x - 1) := by
    have e6 : cfc (fun y => g y - 1) x = c - 1 := by
      rw [cfc_sub g (fun _ => (1 : ℝ)) x hgc continuousOn_const, cfc_const_one ℝ x]
    have e7 : cfc (fun y => h y * (y - 1)) x = cfc h x * (x - 1) := by
      rw [cfc_mul h (fun y => y - 1) x hhc (continuousOn_id.sub continuousOn_const),
        cfc_sub (fun y => y) (fun _ => (1 : ℝ)) x continuousOn_id continuousOn_const,
        cfc_id' ℝ x, cfc_const_one ℝ x]
    rw [← e6, ← e7]
    apply cfc_congr
    intro y hy
    have hy0 := hpos y hy
    have hs := Real.sqrt_pos.2 hy0
    simp only [hg, hh]
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    field_simp
    nlinarith [hsq]
  have hcp : c * p = p := by
    have e8 : (c - 1) * p = 0 := by
      rw [hc1, mul_assoc, hsa, sub_sub_cancel_left, neg_mul, hep, neg_zero, mul_zero]
    rw [sub_mul, one_mul, sub_eq_zero] at e8
    exact e8
  have hhn : ‖cfc h x‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro y hy
    have hy0 := hspec y hy
    have hs := Real.sqrt_pos.2 (hpos y hy)
    have hs2 : 1 / 2 ≤ Real.sqrt y := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    have hden : 1 ≤ Real.sqrt y * (1 + Real.sqrt y) := by nlinarith
    simp only [hh, norm_neg, norm_inv, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hden
  -- the unitary `w = a c`
  set w : E →L[ℂ] E := a * c with hw
  have hww : star w * w = 1 := by
    rw [hw, star_mul, hcsa.star_eq]
    calc c * star a * (a * c) = c * (star a * a) * c := by simp only [mul_assoc]
      _ = 1 := hcxc
  have hwp : w * p = p := by
    show a * c * p = p
    rw [mul_assoc, hcp, hap]
  have haw : ‖a - w‖ ≤ 2 * δ ^ 2 := by
    have e9 : a - w = a * cfc h x * e := by
      have : 1 - c = cfc h x * e := by
        have hx1 : x - 1 = -e := by
          rw [hsa]; abel
        have := hc1
        rw [hx1, mul_neg] at this
        rw [← neg_sub, this, neg_neg]
      have e10 : a - a * c = a * (1 - c) := by rw [mul_sub, mul_one]
      show a - a * c = a * cfc h x * e
      rw [e10, this, mul_assoc]
    rw [e9]
    calc ‖a * cfc h x * e‖ ≤ ‖a‖ * ‖cfc h x‖ * ‖e‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ 2 * 1 * δ ^ 2 := by gcongr
      _ = 2 * δ ^ 2 := by ring
  have hvw : ‖v - w‖ ≤ 4 * δ := by
    calc ‖v - w‖ = ‖(v - a) + (a - w)‖ := by abel_nf
      _ ≤ ‖v - a‖ + ‖a - w‖ := norm_add_le _ _
      _ ≤ 3 * δ + 2 * δ ^ 2 := by gcongr
      _ ≤ 4 * δ := by nlinarith
  exact ⟨w, hww, hvw, hwp⟩

end Claim412Aux

open Claim412Aux

theorem claim412_aux (ι : Type) [Fintype ι] [DecidableEq ι] (V : UGrp ι) (P : Op ι) (hP : IsProjector P)
    (δ : ℝ) (hδ : opNorm ((V : Op ι) * P - P) ≤ δ) (hδ2 : δ < 1 / 2) :
    ∃ W : UGrp ι, opNorm ((V : Op ι) - (W : Op ι)) ≤ 4 * δ ∧ (W : Op ι) * P = P := by
  have hδ0 : 0 ≤ δ := le_trans (opNorm_nonneg' _) hδ
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- trivial register: every operator is `0`
    refine ⟨1, ?_, ?_⟩
    · have : (V : Op ι) - ((1 : UGrp ι) : Op ι) = 0 := by ext i; exact (IsEmpty.false i).elim
      rw [this, opNorm_eq, map_zero, norm_zero]; positivity
    · ext i; exact (IsEmpty.false i).elim
  set φ := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) with hφ
  set v : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := φ (V : Op ι) with hv
  set p : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := φ P with hp
  have hvv : star v * v = 1 := by
    have h : star (V : Op ι) * (V : Op ι) = 1 := Matrix.mem_unitaryGroup_iff'.1 V.2
    rw [hv, ← map_star, ← map_mul, h, map_one]
  have hps : star p = p := by
    rw [hp, ← map_star, Matrix.star_eq_conjTranspose, hP.1]
  have hpp : p * p = p := by
    rw [hp, ← map_mul, hP.2]
  have hvp : ‖v * p - p‖ ≤ δ := by
    rw [opNorm_eq, map_sub, map_mul] at hδ; exact hδ
  obtain ⟨w, hww, hvw, hwp⟩ := cstar_core v p hvv hps hpp δ hvp hδ0 hδ2
  -- back to matrices
  set W : Op ι := φ.symm w with hW
  have hWu : W ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have : φ (star W * W) = φ 1 := by
      rw [map_mul, map_star, hW, StarAlgEquiv.apply_symm_apply, map_one, hww]
    exact φ.injective this
  refine ⟨⟨W, hWu⟩, ?_, ?_⟩
  · rw [opNorm_eq]
    have : φ ((V : Op ι) - W) = v - w := by
      rw [map_sub, hW, StarAlgEquiv.apply_symm_apply]
    simp only
    rw [this]; exact hvw
  · have h5 : φ (W * P) = φ P := by
      rw [map_mul, hW, StarAlgEquiv.apply_symm_apply]; exact hwp
    exact φ.injective h5


lemma ancOnes_one_eq (m n : ℕ) : ancOnes m (1 : QOp n) =
    Matrix.diagonal (fun z : Bits m => if (∀ i : Fin m, (i : ℕ) < m - n → z i = true) then (1 : ℂ) else 0) := by
  ext z z'
  simp only [ancOnes, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hzz : z = z'
  · subst hzz
    by_cases hc : ∀ i : Fin m, (i : ℕ) < m - n → z i = true
    · simp [hc]
    · simp [hc]
  · rw [if_neg hzz]
    split_ifs with h1 h2
    · exfalso
      apply hzz
      funext i
      by_cases hi : (i : ℕ) < m - n
      · rw [h1.1 i hi, h1.2 i hi]
      · have ht : (i : ℕ) - (m - n) < n := by omega
        have h3 := congrFun h2 ⟨(i : ℕ) - (m - n), ht⟩
        simp only [lastBits] at h3
        have hlt : m - n + ((i : ℕ) - (m - n)) < m := by omega
        rw [dif_pos hlt, dif_pos hlt] at h3
        have hidx : (⟨m - n + ((i : ℕ) - (m - n)), hlt⟩ : Fin m) = i := by
          ext; simp only; omega
        rwa [hidx] at h3
    · rfl
    · rfl

lemma ancOnes_isProjector (m n : ℕ) : IsProjector (ancOnes m (1 : QOp n)) := by
  rw [ancOnes_one_eq]
  constructor
  · rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext z
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext z
    split_ifs <;> simp

theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (r n n' : ℕ) (V0 V1 : UGrp (Bits (r + n'))) (U : UGrp (Bits r)) (ε : ℝ), 0 ≤ ε →
      opNorm ((V1 : QOp (r + n'))ᴴ * (kronIdU n' U : QOp (r + n')) * (V0 : QOp (r + n')) *
          ancOnes (r + n') (1 : QOp n) - ancOnes (r + n') (1 : QOp n)) ≤ Real.sqrt ε →
      ∃ U' : UGrp (Bits (r + n')),
        opNorm ((V1 : QOp (r + n'))ᴴ * (kronIdU n' U : QOp (r + n')) * (V0 : QOp (r + n')) -
            (U' : QOp (r + n'))) ≤ C * Real.sqrt ε ∧
          (U' : QOp (r + n')) * ancOnes (r + n') (1 : QOp n) = ancOnes (r + n') (1 : QOp n) := by
  refine ⟨4, by norm_num, ?_⟩
  intro r n n' V0 V1 U ε hε hle
  set M : UGrp (Bits (r + n')) := star V1 * kronIdU n' U * V0 with hM
  have hMc : (M : QOp (r + n')) =
      (V1 : QOp (r + n'))ᴴ * (kronIdU n' U : QOp (r + n')) * (V0 : QOp (r + n')) := by
    rw [hM]
    simp only [Submonoid.coe_mul, Matrix.star_eq_conjTranspose]
    rfl
  rw [← hMc] at hle ⊢
  by_cases hsmall : Real.sqrt ε < 1 / 2
  · exact claim412_aux _ M _ (ancOnes_isProjector (r + n') n) (Real.sqrt ε) hle hsmall
  · push Not at hsmall
    refine ⟨1, ?_, by simp⟩
    have hb : opNorm ((M : QOp (r + n')) - ((1 : UGrp (Bits (r + n'))) : QOp (r + n'))) ≤ 2 := by
      rw [opNorm_eq, map_sub]
      set φ := Matrix.toEuclideanCLM (n := Bits (r + n')) (𝕜 := ℂ) with hφ
      have hMu : star (φ (M : QOp (r + n'))) * φ (M : QOp (r + n')) = 1 := by
        have h : star (M : QOp (r + n')) * (M : QOp (r + n')) = 1 :=
          Matrix.mem_unitaryGroup_iff'.1 M.2
        rw [← map_star, ← map_mul, h, map_one]
      have h1 : ‖φ (M : QOp (r + n'))‖ ≤ 1 := norm_unitary_le hMu
      have h2 : ‖φ ((1 : UGrp (Bits (r + n'))) : QOp (r + n'))‖ ≤ 1 := by
        rw [show ((1 : UGrp (Bits (r + n'))) : QOp (r + n')) = 1 from rfl, map_one]
        exact ContinuousLinearMap.norm_id_le
      calc ‖φ (M : QOp (r + n')) - φ ((1 : UGrp (Bits (r + n'))) : QOp (r + n'))‖
          ≤ ‖φ (M : QOp (r + n'))‖ + ‖φ ((1 : UGrp (Bits (r + n'))) : QOp (r + n'))‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    linarith
