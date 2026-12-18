-- Prove2me | solution 1 for CoherentQLDPC.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:24.371058+00:00
-- url     : https://prove2.me/submissions/75a6ac7c-e598-4159-9827-951316a96661

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise
import Theorems.hex_73.hex_90.Thm_CoherentQLDPC_lemma_11

open Matrix
open scoped ENNReal

open CoherentQLDPC

set_option linter.unusedSectionVars false

namespace CQAux39T

open scoped MatrixOrder ComplexOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma spec_nonneg (M : Matrix κ κ ℂ) : ∀ x ∈ spectrum ℝ (Mᴴ * M), 0 ≤ x := by
  intro x hx
  have hA := posSemidef_conjTranspose_mul_self M
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma sa (M : Matrix κ κ ℂ) : IsSelfAdjoint (Mᴴ * M) :=
  (posSemidef_conjTranspose_mul_self M).isHermitian

lemma fin_cont (M : Matrix κ κ ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (Mᴴ * M)) :=
  Matrix.finite_real_spectrum.continuousOn _

/-- `|M| = (M†M)^{1/2}`. -/
noncomputable def absM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := cfc Real.sqrt (Mᴴ * M)
/-- The pseudo-inverse of `|M|`. -/
noncomputable def pinvM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
/-- The support projection of `M†M`. -/
noncomputable def projM (M : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
/-- The partial isometry of the polar decomposition `M = W |M|`. -/
noncomputable def polW (M : Matrix κ κ ℂ) : Matrix κ κ ℂ := M * pinvM M

lemma pinvM_herm (M : Matrix κ κ ℂ) : (pinvM M)ᴴ = pinvM M := by
  have : IsSelfAdjoint (pinvM M) := cfc_predicate _ _
  exact this

lemma projM_herm (M : Matrix κ κ ℂ) : (projM M)ᴴ = projM M := by
  have : IsSelfAdjoint (projM M) := cfc_predicate _ _
  exact this

lemma pinv_abs (M : Matrix κ κ ℂ) : pinvM M * absM M = projM M := by
  unfold pinvM absM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x hx => ?_
  have hx0 := spec_nonneg M x hx
  split_ifs with h
  · subst h; simp
  · have : Real.sqrt x ≠ 0 := by
      rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
    exact inv_mul_cancel₀ this

lemma mul_projM (M : Matrix κ κ ℂ) : M * projM M = M := by
  have h0 : (M * (1 - projM M))ᴴ * (M * (1 - projM M)) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projM_herm]
    have e : (1 - projM M) * Mᴴ * (M * (1 - projM M)) = (1 - projM M) * (Mᴴ * M) * (1 - projM M) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    have h1 : (1 - projM M) = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
      unfold projM
      rw [cfc_sub _ _ _ (fin_cont M _) (fin_cont M _), cfc_const_one ℝ (Mᴴ * M) (sa M)]
    rw [h1]
    calc cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) * (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M)
        = cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) *
            cfc (fun x : ℝ => x) (Mᴴ * M) *
          cfc (fun x : ℝ => 1 - if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
          rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
      _ = cfc (fun x : ℝ => (1 - if x = 0 then (0 : ℝ) else 1) * x *
            (1 - if x = 0 then (0 : ℝ) else 1)) (Mᴴ * M) := by
          rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
            ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
      _ = cfc (fun _ : ℝ => (0 : ℝ)) (Mᴴ * M) := by
          refine cfc_congr fun x _ => ?_
          split_ifs with h
          · subst h; simp
          · simp
      _ = 0 := cfc_zero ℝ _
  have h1 := (Matrix.conjTranspose_mul_self_eq_zero).mp h0
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h1
  exact h1.symm

lemma polW_abs (M : Matrix κ κ ℂ) : polW M * absM M = M := by
  unfold polW
  rw [Matrix.mul_assoc, pinv_abs, mul_projM]

lemma polW_star_polW (M : Matrix κ κ ℂ) : (polW M)ᴴ * polW M = projM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm]
  have e : pinvM M * Mᴴ * (M * pinvM M) = pinvM M * (Mᴴ * M) * pinvM M := by
    simp only [Matrix.mul_assoc]
  rw [e]
  unfold pinvM projM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) *
        cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) := by rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _),
          ← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        split_ifs with h
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
              = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by rw [h2]
            _ = 1 := by field_simp

lemma polW_star_M (M : Matrix κ κ ℂ) : (polW M)ᴴ * M = absM M := by
  unfold polW
  rw [Matrix.conjTranspose_mul, pinvM_herm, Matrix.mul_assoc]
  unfold pinvM absM
  calc cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * (Mᴴ * M)
      = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) (Mᴴ * M) * cfc (fun x : ℝ => x) (Mᴴ * M) := by
        rw [cfc_id' ℝ (Mᴴ * M) (sa M)]
    _ = cfc (fun x : ℝ => (Real.sqrt x)⁻¹ * x) (Mᴴ * M) := by
        rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
    _ = cfc Real.sqrt (Mᴴ * M) := by
        refine cfc_congr fun x hx => ?_
        have hx0 := spec_nonneg M x hx
        by_cases h : x = 0
        · subst h; simp
        · have hs : Real.sqrt x ≠ 0 := by
            rw [Real.sqrt_ne_zero']; exact lt_of_le_of_ne hx0 (Ne.symm h)
          have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          calc (Real.sqrt x)⁻¹ * x = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) := by rw [h2]
            _ = Real.sqrt x := by field_simp

lemma traceNorm_eq_polW (M : Matrix κ κ ℂ) :
    QAlgorithms.traceNorm M = ((polW M)ᴴ * M).trace.re := by
  rw [polW_star_M]; rfl

lemma projM_idem (M : Matrix κ κ ℂ) : projM M * projM M = projM M := by
  unfold projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs <;> simp

lemma one_sub_proj_psd {Q : Matrix κ κ ℂ} (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) :
    (1 - Q).PosSemidef := by
  have : 1 - Q = (1 - Q)ᴴ * (1 - Q) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQQ]
    abel
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma pinv_proj (M : Matrix κ κ ℂ) : pinvM M * projM M = pinvM M := by
  unfold pinvM projM
  rw [← cfc_mul _ _ _ (fin_cont M _) (fin_cont M _)]
  refine cfc_congr fun x _ => ?_
  split_ifs with h
  · subst h; simp
  · simp

lemma polW_polW_star_idem (M : Matrix κ κ ℂ) :
    polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) = polW M * (polW M)ᴴ := by
  have e : polW M * (polW M)ᴴ * (polW M * (polW M)ᴴ) =
      polW M * ((polW M)ᴴ * polW M) * (polW M)ᴴ := by simp only [Matrix.mul_assoc]
  rw [e, polW_star_polW]
  have h : polW M * projM M = polW M := by
    unfold polW; rw [Matrix.mul_assoc, pinv_proj]
  rw [h]

lemma one_sub_WWs_psd (M : Matrix κ κ ℂ) : (1 - polW M * (polW M)ᴴ).PosSemidef := by
  apply one_sub_proj_psd
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · exact polW_polW_star_idem M

lemma one_sub_WsW_psd (M : Matrix κ κ ℂ) : (1 - (polW M)ᴴ * polW M).PosSemidef := by
  rw [polW_star_polW]
  exact one_sub_proj_psd (projM_herm M) (projM_idem M)

lemma absM_psd (M : Matrix κ κ ℂ) : (absM M).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  unfold absM
  exact cfc_nonneg fun x _ => Real.sqrt_nonneg x


/-- Hölder-type bound: `|Tr(XP)| ≤ s Tr P` for `P ≥ 0` and `X†X ≤ s²`. -/
lemma abs_trace_mul_psd_le (X P : Matrix κ κ ℂ) (hP : P.PosSemidef) (s : ℝ) (hs : 0 ≤ s)
    (hX : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X).PosSemidef) :
    ‖(X * P).trace‖ ≤ s * P.trace.re := by
  obtain ⟨V, d, hspec, hVV, hVV', hdnn, htrP⟩ : ∃ (V : Matrix κ κ ℂ) (d : κ → ℝ),
      P = V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        (∀ k, 0 ≤ d k) ∧ P.trace.re = ∑ k, d k := by
    refine ⟨(hP.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ), hP.isHermitian.eigenvalues,
      ?_, ?_, ?_, hP.eigenvalues_nonneg, ?_⟩
    · have := hP.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff'] at this
      exact this
    · have := (hP.isHermitian.eigenvectorUnitary).2
      rw [Matrix.mem_unitaryGroup_iff] at this
      exact this
    · rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix κ κ ℂ, Y = Vᴴ * X * V := ⟨_, rfl⟩
  have htr : (X * P).trace = ∑ k, Y k k * (d k : ℂ) := by
    rw [hspec]
    have e : X * (V * Matrix.diagonal (fun k => (d k : ℂ)) * Vᴴ) =
        (X * V * Matrix.diagonal (fun k => (d k : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hY, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
  have hpsd : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same V
    have e : Vᴴ * (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Xᴴ * X) * V =
        ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV,
        sub_right_inj, hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      have e2 : Vᴴ * (Xᴴ * V) * (Vᴴ * X * V) = Vᴴ * Xᴴ * (V * Vᴴ) * X * V := by
        simp only [Matrix.mul_assoc]
      rw [e2, hVV', Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e] at h
    exact h
  -- the diagonal entries of `Y` are bounded by `s`
  have hYkk : ∀ k, ‖Y k k‖ ≤ s := by
    intro k
    have h0 : 0 ≤ (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k := hpsd.diag_nonneg
    have hre := (Complex.nonneg_iff.mp h0).1
    have hent : ((((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Yᴴ * Y) k k).re =
        s ^ 2 - ∑ j, ‖Y j k‖ ^ 2 := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.mul_apply, Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hent] at hre
    have hle : ‖Y k k‖ ^ 2 ≤ ∑ j, ‖Y j k‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖Y j k‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    have : ‖Y k k‖ ^ 2 ≤ s ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs (by norm_num)).mp this
  rw [htr, htrP]
  calc ‖∑ k, Y k k * (d k : ℂ)‖ ≤ ∑ k, ‖Y k k * (d k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k, s * d k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdnn k)]
        exact mul_le_mul_of_nonneg_right (hYkk k) (hdnn k)
    _ = s * ∑ k, d k := by rw [Finset.mul_sum]


lemma psd_smul_nonneg {A : Matrix κ κ ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (((r : ℝ) : ℂ) • A).PosSemidef :=
  hA.smul (Complex.zero_le_real.mpr hr)

/-- **Key estimate.** If `U` is unitary and `‖U − c‖ ≤ s` (in the form `(U−c)†(U−c) ≤ s²`), then
`‖U Z U† − Z‖₁ ≤ 2 s ‖Z‖₁`. -/
lemma conj_sub_bound (U Z : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (c : ℂ) (s : ℝ)
    (hs : 0 ≤ s)
    (hUc : (((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (U - c • 1)ᴴ * (U - c • 1)).PosSemidef) :
    QAlgorithms.traceNorm (U * Z * Uᴴ - Z) ≤ 2 * s * QAlgorithms.traceNorm Z := by
  obtain ⟨M, hM⟩ : ∃ M, M = U * Z * Uᴴ - Z := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨W, hW⟩ : ∃ W, W = polW M := ⟨_, rfl⟩
  have hWW : (1 - W * Wᴴ).PosSemidef := by rw [hW]; exact one_sub_WWs_psd M
  obtain ⟨E, hE⟩ : ∃ E, E = U - c • (1 : Matrix κ κ ℂ) := ⟨_, rfl⟩
  rw [← hE] at hUc
  set S : Matrix κ κ ℂ := ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) with hS
  -- the operator `B` with `Tr(W† M) = Tr(B Z)`
  set B : Matrix κ κ ℂ := Uᴴ * Wᴴ * U - Wᴴ with hB
  have htrace : (Wᴴ * M).trace = (B * Z).trace := by
    rw [hM, hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    congr 1
    rw [show Wᴴ * (U * Z * Uᴴ) = (Wᴴ * U * Z) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- `B = U† (A − A')`
  set A : Matrix κ κ ℂ := Wᴴ * E with hA
  set A' : Matrix κ κ ℂ := E * Wᴴ with hA'
  have hBA : B = Uᴴ * (A - A') := by
    rw [hB, hA, hA', hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← Matrix.mul_assoc, hU1]
    abel
  have hBB : Bᴴ * B = (A - A')ᴴ * (A - A') := by
    rw [hBA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show (A - A')ᴴ * U * (Uᴴ * (A - A')) = (A - A')ᴴ * (U * Uᴴ) * (A - A') by
      simp only [Matrix.mul_assoc], hU2, Matrix.mul_one]
  -- `S − A†A ≥ 0` and `S − A'†A' ≥ 0`
  have hAA : (S - Aᴴ * A).PosSemidef := by
    have e : S - Aᴴ * A = (S - Eᴴ * E) + Eᴴ * (1 - W * Wᴴ) * E := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact hUc.add (hWW.conjTranspose_mul_mul_same E)
  have hAA' : (S - A'ᴴ * A').PosSemidef := by
    have e : S - A'ᴴ * A' = ((s ^ 2 : ℝ) : ℂ) • (1 - W * Wᴴ) + W * (S - Eᴴ * E) * Wᴴ := by
      rw [hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      abel
    rw [e]
    have h2 := hUc.mul_mul_conjTranspose_same W
    exact (psd_smul_nonneg hWW (sq_nonneg s)).add h2
  -- `4 s² − B†B ≥ 0`
  have hB4 : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B).PosSemidef := by
    rw [hBB]
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (A - A')ᴴ * (A - A') =
        ((2 : ℝ) : ℂ) • (S - Aᴴ * A) + ((2 : ℝ) : ℂ) • (S - A'ᴴ * A') + (A + A')ᴴ * (A + A') := by
      rw [hS, Matrix.conjTranspose_sub, Matrix.conjTranspose_add]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_sub,
        smul_add, smul_smul]
      have : ((2 * s) ^ 2 : ℝ) = 2 * s ^ 2 + 2 * s ^ 2 := by ring
      rw [this, Complex.ofReal_add, add_smul]
      simp only [Complex.ofReal_mul]
      module
    rw [e]
    exact ((psd_smul_nonneg hAA (by norm_num)).add (psd_smul_nonneg hAA' (by norm_num))).add
      (posSemidef_conjTranspose_mul_self _)
  -- Hölder with the polar decomposition of `Z`
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ)).PosSemidef := by
    have e : (((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (B * WZ)ᴴ * (B * WZ) =
        WZᴴ * ((((2 * s) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Bᴴ * B) * WZ +
          (((2 * s) ^ 2 : ℝ) : ℂ) • (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_sub, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hB4.conjTranspose_mul_mul_same WZ).add (psd_smul_nonneg hWZ1 (sq_nonneg _))
  have hmain := abs_trace_mul_psd_le (B * WZ) (absM Z) (absM_psd Z) (2 * s) (by linarith) hX
  have htrZ : (B * Z).trace = (B * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [traceNorm_eq_polW, ← hW, htrace, htrZ]
  calc ((B * WZ * absM Z).trace).re ≤ ‖(B * WZ * absM Z).trace‖ := Complex.re_le_norm _
    _ ≤ 2 * s * (absM Z).trace.re := hmain
    _ = 2 * s * QAlgorithms.traceNorm Z := rfl


/-! ### The gate `u = e^{−iηh}` in an eigenbasis of `h` -/

section gate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma eig_abs_le {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (hn : opNorm h ≤ 1) (k : ι) :
    |hh.eigenvalues k| ≤ 1 := by
  have hv := hh.mulVec_eigenvectorBasis k
  have hnorm : ‖hh.eigenvectorBasis k‖ = 1 := hh.eigenvectorBasis.orthonormal.1 k
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) h (hh.eigenvectorBasis k) =
      ((hh.eigenvalues k : ℝ) : ℂ) • hh.eigenvectorBasis k := by
    show WithLp.toLp 2 (h *ᵥ (hh.eigenvectorBasis k).ofLp) = _
    rw [hv]
    rfl
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) h).le_opNorm (hh.eigenvectorBasis k)
  rw [h1, norm_smul, hnorm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h2
  exact h2.trans hn

/-- Conjugation of diagonal matrices by a unitary. -/
noncomputable def cd (V : Matrix ι ι ℂ) (a : ι → ℂ) : Matrix ι ι ℂ := V * Matrix.diagonal a * Vᴴ

lemma cd_mul {V : Matrix ι ι ℂ} (hVV : Vᴴ * V = 1) (a b : ι → ℂ) :
    cd V a * cd V b = cd V (fun k => a k * b k) := by
  unfold cd
  rw [show V * Matrix.diagonal a * Vᴴ * (V * Matrix.diagonal b * Vᴴ) =
    V * Matrix.diagonal a * (Vᴴ * V) * Matrix.diagonal b * Vᴴ by simp only [Matrix.mul_assoc],
    hVV, Matrix.mul_one, Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]

lemma cd_conjTranspose (V : Matrix ι ι ℂ) (a : ι → ℂ) :
    (cd V a)ᴴ = cd V (fun k => star (a k)) := by
  unfold cd
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

lemma cd_const {V : Matrix ι ι ℂ} (hVV' : V * Vᴴ = 1) (c : ℂ) :
    cd V (fun _ => c) = c • (1 : Matrix ι ι ℂ) := by
  unfold cd
  rw [show Matrix.diagonal (fun _ : ι => c) = c • (1 : Matrix ι ι ℂ) by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV']

lemma cd_sub (V : Matrix ι ι ℂ) (a b : ι → ℂ) :
    cd V a - cd V b = cd V (fun k => a k - b k) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

/-- `e^{−iηh} = V diag(e^{−iηλ_k}) V†`. -/
lemma exp_eq_cd {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (η : ℝ) :
    NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) =
      cd (hh.eigenvectorUnitary : Matrix ι ι ℂ)
        (fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))) := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hspec : h = V * Matrix.diagonal (fun k => (hh.eigenvalues k : ℂ)) * Vᴴ := by
    have := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  let Vu : (Matrix ι ι ℂ)ˣ := ⟨V, Vᴴ, hVV', hVV⟩
  have e1 : (-(Complex.I * (η : ℂ))) • h =
      (Vu : Matrix ι ι ℂ) * Matrix.diagonal (fun k => (-(Complex.I * (η : ℂ))) *
        (hh.eigenvalues k : ℂ)) * ((Vu⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    show _ = V * _ * Vᴴ
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  have hfun : NormedSpace.exp (fun k => (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) =
      fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ)) := by
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [e1, Matrix.exp_units_conj, Matrix.exp_diagonal, hfun]
  rfl

lemma norm_exp_sub_cos_sq (η lam : ℝ) (hlam : |lam| ≤ 1) (hη : |η| ≤ Real.pi / 2) :
    ‖Complex.exp ((-(Complex.I * (η : ℂ))) * (lam : ℂ)) - (Real.cos |η| : ℂ)‖ ^ 2 ≤
      Real.sin |η| ^ 2 := by
  have e : (-(Complex.I * (η : ℂ))) * (lam : ℂ) = ((-(η * lam) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring_nf
  have hc : Real.cos |η| ≤ Real.cos (η * lam) := by
    rw [← Real.cos_abs (η * lam)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · linarith [Real.pi_pos, abs_nonneg η]
    · rw [abs_mul]
      calc |η| * |lam| ≤ |η| * 1 := mul_le_mul_of_nonneg_left hlam (abs_nonneg _)
        _ = |η| := mul_one _
  have hc0 : 0 ≤ Real.cos |η| :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, abs_nonneg η]) hη
  have h1 := Real.sin_sq_add_cos_sq (η * lam)
  have h2 := Real.sin_sq_add_cos_sq |η|
  simp only [Real.cos_neg, Real.sin_neg]
  nlinarith [mul_le_mul_of_nonneg_left hc hc0]

end gate

end CQAux39T

namespace CQAux39T

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma stab_eq (u : Matrix ι ι ℂ) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    RandomDimReduction.Channel.stabilize (Ad u - id) Y =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u)ᴴ - Y := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  unfold RandomDimReduction.Channel.stabilize
  show (u * (Matrix.of fun x y => Y (i1, x) (j1, y)) * uᴴ -
      (Matrix.of fun x y => Y (i1, x) (j1, y))) i2 j2 = _
  simp only [Matrix.sub_apply, Matrix.of_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    star_mul', Finset.sum_mul]
  have hR : ∀ x x1 : ι, (∑ x2 : ι, ∑ x3 : ι, if i1 = x2 then u i2 x3 * Y (x2, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0) else 0) =
      ∑ x3 : ι, u i2 x3 * Y (i1, x3) (x, x1) * star (if j1 = x then u j2 x1 else 0) := by
    intro x x1
    rw [Finset.sum_eq_single i1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hR]
  have hR2 : (∑ x : ι, ∑ x1 : ι, ∑ x3 : ι, u i2 x3 * Y (i1, x3) (x, x1) *
      star (if j1 = x then u j2 x1 else 0)) =
      ∑ x1 : ι, ∑ x3 : ι, u i2 x3 * Y (i1, x3) (j1, x1) * star (u j2 x1) := by
    rw [Finset.sum_eq_single j1]
    · simp only [if_true]
    · intro b _ hb
      have : (j1 = b) = False := by simp [Ne.symm hb]
      simp only [this, if_false, star_zero, mul_zero, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR2]

end CQAux39T

namespace CQAux39U

open CQAux39T
open scoped MatrixOrder ComplexOrder

section tn

variable {κ : Type} [Fintype κ] [DecidableEq κ]

local notation "N" => QAlgorithms.traceNorm

lemma hold_contr (W Z : Matrix κ κ ℂ) (hW : (1 - W * Wᴴ).PosSemidef) :
    ‖(Wᴴ * Z).trace‖ ≤ N Z := by
  obtain ⟨WZ, hWZ⟩ : ∃ WZ, WZ = polW Z := ⟨_, rfl⟩
  have hZ : Z = WZ * absM Z := by rw [hWZ, polW_abs]
  have hWZ1 : (1 - WZᴴ * WZ).PosSemidef := by rw [hWZ]; exact one_sub_WsW_psd Z
  have hX : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)).PosSemidef := by
    have e : ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - (Wᴴ * WZ)ᴴ * (Wᴴ * WZ)) =
        WZᴴ * (1 - W * Wᴴ) * WZ + (1 - WZᴴ * WZ) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [e]
    exact (hW.conjTranspose_mul_mul_same WZ).add hWZ1
  have h := abs_trace_mul_psd_le (Wᴴ * WZ) (absM Z) (absM_psd Z) 1 zero_le_one hX
  rw [one_mul] at h
  have e2 : (Wᴴ * Z).trace = (Wᴴ * WZ * absM Z).trace := by
    conv_lhs => rw [hZ]
    rw [Matrix.mul_assoc]
  rw [e2]
  exact h

lemma tn_nonneg (A : Matrix κ κ ℂ) : 0 ≤ N A := by
  have h := (absM_psd A).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

lemma tn_add (A B : Matrix κ κ ℂ) : N (A + B) ≤ N A + N B := by
  rw [traceNorm_eq_polW]
  have hW := one_sub_WWs_psd (A + B)
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := hold_contr (polW (A + B)) A hW
  have h2 := hold_contr (polW (A + B)) B hW
  have h3 := Complex.re_le_norm ((polW (A + B))ᴴ * A).trace
  have h4 := Complex.re_le_norm ((polW (A + B))ᴴ * B).trace
  linarith

lemma tn_conj_unitary (U Y : Matrix κ κ ℂ) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    N (U * Y * Uᴴ) ≤ N Y := by
  rw [traceNorm_eq_polW]
  set W := polW (U * Y * Uᴴ) with hWdef
  have hW := one_sub_WWs_psd (U * Y * Uᴴ)
  rw [← hWdef] at hW
  set V := Uᴴ * W * U with hV
  have hVc : (1 - V * Vᴴ).PosSemidef := by
    have hU2' : ∀ X : Matrix κ κ ℂ, U * (Uᴴ * X) = X := by
      intro X; rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
    have e : 1 - V * Vᴴ = Uᴴ * (1 - W * Wᴴ) * U := by
      rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1]
      simp only [Matrix.mul_assoc, hU2']
    rw [e]
    have := hW.conjTranspose_mul_mul_same U
    exact this
  have htr : (Wᴴ * (U * Y * Uᴴ)).trace = (Vᴴ * Y).trace := by
    rw [hV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show Wᴴ * (U * Y * Uᴴ) = (Wᴴ * U * Y) * Uᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact (Complex.re_le_norm _).trans (hold_contr V Y hVc)

lemma absM_smul (c : ℂ) (A : Matrix κ κ ℂ) : absM (c • A) = (‖c‖ : ℂ) • absM A := by
  unfold absM
  have e : (c • A)ᴴ * (c • A) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [e, Complex.coe_smul, ← cfc_comp_smul (‖c‖ ^ 2) Real.sqrt (Aᴴ * A)
    Real.continuous_sqrt.continuousOn (sa A)]
  rw [cfc_congr (g := fun x => ‖c‖ * Real.sqrt x) (fun x hx => by
    simp only [smul_eq_mul]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])]
  rw [cfc_const_mul _ _ _ (fin_cont A _), Complex.coe_smul]

lemma tn_smul (c : ℂ) (A : Matrix κ κ ℂ) : N (c • A) = ‖c‖ * N A := by
  show (absM (c • A)).trace.re = ‖c‖ * (absM A).trace.re
  rw [absM_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma tn_neg (A : Matrix κ κ ℂ) : N (-A) = N A := by
  rw [show -A = (-1 : ℂ) • A by simp, tn_smul]
  simp

lemma tn_sub_comm (A B : Matrix κ κ ℂ) : N (A - B) = N (B - A) := by
  rw [← tn_neg, neg_sub]

lemma tn_sum {ι' : Type} (s : Finset ι') (f : ι' → Matrix κ κ ℂ) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (0 : Matrix κ κ ℂ) = (0 : ℂ) • (0 : Matrix κ κ ℂ) by simp, tn_smul]
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (tn_add _ _).trans (by linarith)

end tn


section stabsec

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma tn_congr_inst {κ : Type} [Fintype κ] (i1 i2 : DecidableEq κ) (A : Matrix κ κ ℂ) :
    @QAlgorithms.traceNorm κ _ i1 A = @QAlgorithms.traceNorm κ _ i2 A := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

/-- `Φ` has stabilized trace-norm bound `K`. -/
def Bnd (Φ : Map ι ι) (K : ℝ) : Prop :=
  ∀ Y : Matrix (ι × ι) (ι × ι) ℂ, N (stab Φ Y) ≤ K * N Y

lemma stab_comp (Φ Ψ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Φ ∘ Ψ) Y = stab Φ (stab Ψ Y) := rfl

lemma stab_add (Φ Ψ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Φ + Ψ) Y = stab Φ Y + stab Ψ Y := by
  ext i j; rfl

lemma stab_sub (Φ Ψ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Φ - Ψ) Y = stab Φ Y - stab Ψ Y := by
  ext i j; rfl

lemma stab_smul (z : ℂ) (Φ : Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (z • Φ) Y = z • stab Φ Y := by
  ext i j; rfl

lemma stab_sum {β : Type} (s : Finset β) (Φ : β → Map ι ι) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (∑ b ∈ s, Φ b) Y = ∑ b ∈ s, stab (Φ b) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, stab_add, ih]

lemma stab_id (Y : Matrix (ι × ι) (ι × ι) ℂ) : stab id Y = Y := by
  ext i j; rfl

lemma stab_Ad (u : Matrix ι ι ℂ) (Y : Matrix (ι × ι) (ι × ι) ℂ) :
    stab (Ad u) Y = Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u * Y *
        (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (1 : Matrix ι ι ℂ) u)ᴴ := by
  have h := stab_eq u Y
  have e : (Ad u : Map ι ι) = (Ad u - id) + id := (sub_add_cancel _ _).symm
  rw [e, stab_add, h, stab_id, sub_add_cancel]

lemma bnd_comp {Φ Ψ : Map ι ι} {K L : ℝ} (hΦ : Bnd Φ K) (hΨ : Bnd Ψ L) (hK : 0 ≤ K) :
    Bnd (Φ ∘ Ψ) (K * L) := by
  intro Y
  rw [stab_comp]
  calc N (stab Φ (stab Ψ Y)) ≤ K * N (stab Ψ Y) := hΦ _
    _ ≤ K * (L * N Y) := mul_le_mul_of_nonneg_left (hΨ Y) hK
    _ = K * L * N Y := by ring

lemma bnd_add {Φ Ψ : Map ι ι} {K L : ℝ} (hΦ : Bnd Φ K) (hΨ : Bnd Ψ L) : Bnd (Φ + Ψ) (K + L) := by
  intro Y
  rw [stab_add]
  calc N (stab Φ Y + stab Ψ Y) ≤ N (stab Φ Y) + N (stab Ψ Y) := tn_add _ _
    _ ≤ K * N Y + L * N Y := add_le_add (hΦ Y) (hΨ Y)
    _ = (K + L) * N Y := by ring

lemma bnd_smul {Φ : Map ι ι} {K : ℝ} (hΦ : Bnd Φ K) (z : ℂ) : Bnd (z • Φ) (‖z‖ * K) := by
  intro Y
  rw [stab_smul, tn_smul]
  calc ‖z‖ * N (stab Φ Y) ≤ ‖z‖ * (K * N Y) := mul_le_mul_of_nonneg_left (hΦ Y) (norm_nonneg _)
    _ = ‖z‖ * K * N Y := by ring

lemma bnd_zero : Bnd (0 : Map ι ι) 0 := by
  intro Y
  have : stab (0 : Map ι ι) Y = (0 : ℂ) • stab (0 : Map ι ι) Y := by
    rw [← stab_smul, zero_smul]
  rw [this, tn_smul]
  simp

lemma bnd_sum {β : Type} (s : Finset β) (Φ : β → Map ι ι) (K : β → ℝ)
    (h : ∀ b ∈ s, Bnd (Φ b) (K b)) : Bnd (∑ b ∈ s, Φ b) (∑ b ∈ s, K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (bnd_zero (ι := ι))
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact bnd_add (h x (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma bnd_mono {Φ : Map ι ι} {K K' : ℝ} (hΦ : Bnd Φ K) (hKK : K ≤ K') : Bnd Φ K' := by
  intro Y
  exact (hΦ Y).trans (mul_le_mul_of_nonneg_right hKK (tn_nonneg _))

lemma bnd_id : Bnd (id : Map ι ι) 1 := by
  intro Y; rw [stab_id, one_mul]

lemma bnd_Ad {u : Matrix ι ι ℂ} (hu1 : uᴴ * u = 1) (hu2 : u * uᴴ = 1) : Bnd (Ad u) 1 := by
  intro Y
  rw [stab_Ad, one_mul]
  apply tn_conj_unitary
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu1, Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu2, Matrix.one_kronecker_one]

lemma bnd_of_dnorm {Φ : Map ι ι} (hlin : ∀ (z : ℂ) X, Φ (z • X) = z • Φ X) {K : ℝ} (hK : 0 ≤ K)
    (h : dnorm Φ ≤ ENNReal.ofReal K) : Bnd Φ K := by
  have hd : ∀ Z : Matrix (ι × ι) (ι × ι) ℂ, N Z ≤ 1 → N (stab Φ Z) ≤ K := by
    intro Z hZ
    have hZ' : @QAlgorithms.traceNorm (ι × ι) _ (fun a b => Classical.propDecidable (a = b)) Z ≤ 1 := by
      rw [tn_congr_inst]; exact hZ
    have h1 : ENNReal.ofReal (@QAlgorithms.traceNorm (ι × ι) _
        (fun a b => Classical.propDecidable (a = b)) (stab Φ Z)) ≤ dnorm Φ := by
      show _ ≤ RandomDimReduction.Channel.diamond Φ
      unfold RandomDimReduction.Channel.diamond
      refine le_trans ?_ (le_iSup₂ Z ?_)
      · apply le_of_eq
        congr 1
        exact tn_congr_inst _ _ _
      · convert hZ' using 2
    have h2 := (ENNReal.ofReal_le_ofReal_iff hK).mp (h1.trans h)
    rw [tn_congr_inst] at h2
    exact h2
  have hstab : ∀ (z : ℂ) (Z : Matrix (ι × ι) (ι × ι) ℂ), stab Φ (z • Z) = z • stab Φ Z := by
    intro z Z
    ext i j
    have key := hlin z (Matrix.of fun x y => Z (i.1, x) (j.1, y))
    have e1 : (Matrix.of fun x y => (z • Z) (i.1, x) (j.1, y)) =
        z • (Matrix.of fun x y => Z (i.1, x) (j.1, y)) := by
      ext x y; simp
    show Φ (Matrix.of fun x y => (z • Z) (i.1, x) (j.1, y)) i.2 j.2 = (z • stab Φ Z) i j
    rw [e1, key]
    rfl
  intro Y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (K + 1) with hδ
  have hδpos : 0 < δ := div_pos hε (by linarith)
  set rr := N Y + δ with hrr
  have hrr0 : 0 < rr := by have := tn_nonneg Y; linarith
  have hZ : N (((1 / rr : ℝ) : ℂ) • Y) ≤ 1 := by
    rw [tn_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hrr0]
    linarith
  have h3 := hd _ hZ
  rw [hstab, tn_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  have h4 : N (stab Φ Y) ≤ K * rr := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hrr0] at h3
    linarith
  have h5 : K * δ ≤ ε := by
    rw [hδ, mul_div_assoc']
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc N (stab Φ Y) ≤ K * rr := h4
    _ = K * N Y + K * δ := by rw [hrr]; ring
    _ ≤ K * N Y + ε := by linarith

end stabsec


lemma exp_herm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ)
    (hh : h.IsHermitian) (η : ℝ) :
    (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h))ᴴ *
        NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) = 1 ∧
      NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) *
        (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h))ᴴ = 1 := by
  set V : Matrix ι ι ℂ := (hh.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hVV : Vᴴ * V = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hVV' : V * Vᴴ = 1 := by
    have := (hh.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  set e : ι → ℂ := fun k => Complex.exp ((-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ))
    with he
  have hucd : NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h) = cd V e := exp_eq_cd hh η
  have hnorm_e : ∀ k, ‖e k‖ = 1 := by
    intro k
    have : (-(Complex.I * (η : ℂ))) * (hh.eigenvalues k : ℂ) =
        ((-(η * hh.eigenvalues k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [he, this, Complex.norm_exp_ofReal_mul_I]
  have hse : ∀ k, star (e k) * e k = 1 := by
    intro k
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hnorm_e k]
    norm_num
  have hes : ∀ k, e k * star (e k) = 1 := fun k => by rw [mul_comm]; exact hse k
  constructor
  · rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hse]
    rw [cd_const hVV', one_smul]
  · rw [hucd, cd_conjTranspose, cd_mul hVV]
    simp only [hes]
    rw [cd_const hVV', one_smul]

section circ

variable {n D r : ℕ} (c : Circuit n D r)

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma gate_unitary (η : ℝ) (α : Loc c.size) :
    (c.gate η α)ᴴ * c.gate η α = 1 ∧ c.gate η α * (c.gate η α)ᴴ = 1 :=
  exp_herm_unitary (c.gen α) (c.gen_hermitian α) η

lemma F_smul (η : ℝ) (α : Loc c.size) (z : ℂ) (X : QOp n) : c.F η α (z • X) = z • c.F η α X := by
  show c.gate η α * (z • X) * (c.gate η α)ᴴ - z • X = z • (c.gate η α * X * (c.gate η α)ᴴ - X)
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma bnd_foldl {η a : ℝ} (ha : 0 ≤ a) (hF : ∀ α, Bnd (c.F η α) a) :
    ∀ (L : List (Loc c.size)) (acc : Map (Qb n) (Qb n)) (K0 : ℝ), 0 ≤ K0 → Bnd acc K0 →
      Bnd (L.foldl (fun acc α => c.F η α ∘ acc) acc) (a ^ L.length * K0)
  | [], acc, K0, _, h => by simpa using h
  | α :: L, acc, K0, hK0, h => by
    rw [List.foldl_cons, List.length_cons]
    have := bnd_foldl ha hF L (c.F η α ∘ acc) (a * K0) (mul_nonneg ha hK0) (bnd_comp (hF α) h ha)
    convert this using 1
    ring

lemma mem_locList (α : Loc c.size) : α ∈ locList c.size := by
  obtain ⟨t, x⟩ := α
  unfold locList
  rw [List.mem_flatMap]
  exact ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩⟩

lemma locList_nodup : (locList c.size).Nodup := by
  unfold locList
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (List.nodup_finRange _).map (fun x y h => by
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h; exact h), ?_⟩
  refine (List.nodup_finRange D).pairwise_of_forall_ne fun t₁ _ t₂ _ hne => ?_
  rw [Function.onFun, List.disjoint_left]
  intro a ha hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, hy⟩ := List.mem_map.mp hb
  exact hne (congrArg Sigma.fst hy).symm

lemma filter_length (K : Finset (Loc c.size)) (p : Loc c.size → Bool)
    (hp : ∀ α, p α = true ↔ α ∈ K) : ((locList c.size).filter p).length = K.card := by
  classical
  have hnd := (locList_nodup c).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext α
  rw [List.mem_toFinset, List.mem_filter, hp]
  exact ⟨fun h => h.2, fun h => ⟨mem_locList c α, h⟩⟩

lemma bnd_FB {η a : ℝ} (ha : 0 ≤ a) (hF : ∀ α, Bnd (c.F η α) a) (K : Finset (Loc c.size)) :
    Bnd (c.FB η K) (a ^ K.card) := by
  unfold Circuit.FB Circuit.ordComp
  have := bnd_foldl c ha hF ((locList c.size).filter fun α => α ∈ K) id 1 zero_le_one bnd_id
  rw [filter_length c K _ (fun α => by simp), mul_one] at this
  exact this

end circ


section expand

variable {n D r : ℕ} (c : Circuit n D r)

lemma Ad_comp (u v : QOp n) : (Ad u : Map (Qb n) (Qb n)) ∘ Ad v = Ad (u * v) := by
  funext X
  simp only [Function.comp_apply, Ad, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma Ad_one : (Ad (1 : QOp n) : Map (Qb n) (Qb n)) = id := by
  funext X
  simp [Ad]

lemma Ad_comp_sum {β : Type} (u : QOp n) (s : Finset β) (Φ : β → Map (Qb n) (Qb n)) :
    (Ad u : Map (Qb n) (Qb n)) ∘ (∑ b ∈ s, Φ b) = ∑ b ∈ s, (Ad u : Map (Qb n) (Qb n)) ∘ Φ b := by
  funext X
  simp only [Function.comp_apply, Finset.sum_apply, Ad, Matrix.mul_sum, Matrix.sum_mul]

lemma id_add_F (η : ℝ) (α : Loc c.size) : (id : Map (Qb n) (Qb n)) + c.F η α = Ad (c.gate η α) := by
  unfold Circuit.F
  abel

/-- Expansion of an ordered product of `id + F_α` over a list. -/
lemma expand (η : ℝ) : ∀ (L : List (Loc c.size)), L.Nodup → ∀ W : Finset (Loc c.size),
    (∀ α ∈ W, α ∈ L) →
    ∑ B ∈ W.powerset, (L.filter (fun α => decide (α ∈ B))).foldl
      (fun acc α => c.F η α ∘ acc) id =
      Ad ((L.map (fun α => if α ∈ W then c.gate η α else 1)).reverse.prod) := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ W hW
    have hW0 : W = ∅ := by
      ext α; simp only [Finset.notMem_empty, iff_false]; intro h; exact absurd (hW α h) (by simp)
    subst hW0
    simp [Ad_one]
  | append_singleton L α ih =>
    intro hnd W hW
    have hαL : α ∉ L := by
      rw [List.nodup_append] at hnd
      intro h
      exact hnd.2.2 α h α (List.mem_singleton_self α) rfl
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hfoldl : ∀ X : List (Loc c.size), (X ++ [α]).foldl (fun acc α => c.F η α ∘ acc) id =
        c.F η α ∘ X.foldl (fun acc α => c.F η α ∘ acc) id := by
      intro X; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprod : ((L ++ [α]).map (fun β => if β ∈ W then c.gate η β else 1)).reverse.prod =
        (if α ∈ W then c.gate η α else 1) *
          (L.map (fun β => if β ∈ W then c.gate η β else 1)).reverse.prod := by
      rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
        List.singleton_append, List.prod_cons]
    by_cases hαW : α ∈ W
    · set W' := W.erase α with hW'
      have hαW' : α ∉ W' := Finset.notMem_erase α W
      have hWins : W = insert α W' := (Finset.insert_erase hαW).symm
      have hW'L : ∀ β ∈ W', β ∈ L := by
        intro β hβ
        have hβW := Finset.mem_of_mem_erase hβ
        have hβα := Finset.ne_of_mem_erase hβ
        rcases List.mem_append.mp (hW β hβW) with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h) hβα
      have hmapL : L.map (fun β => if β ∈ W then c.gate η β else 1) =
          L.map (fun β => if β ∈ W' then c.gate η β else 1) := by
        refine List.map_congr_left fun β hβ => ?_
        have hβα : β ≠ α := fun h => hαL (h ▸ hβ)
        have : (β ∈ W) ↔ (β ∈ W') := by
          rw [hW', Finset.mem_erase]; exact ⟨fun h => ⟨hβα, h⟩, fun h => h.2⟩
        simp only [this]
      rw [hprod, if_pos hαW, hmapL, ← Ad_comp, ← ih hndL W' hW'L, Ad_comp_sum, hWins,
        Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Finset.mem_powerset] at hB
        have hαB : α ∉ B := fun h => hαW' (hB h)
        have hf1 : (L ++ [α]).filter (fun β => decide (β ∈ B)) =
            L.filter (fun β => decide (β ∈ B)) := by
          rw [List.filter_append]
          have : [α].filter (fun β => decide (β ∈ B)) = [] := by simp [hαB]
          rw [this, List.append_nil]
        have hf2 : (L ++ [α]).filter (fun β => decide (β ∈ insert α B)) =
            L.filter (fun β => decide (β ∈ B)) ++ [α] := by
          rw [List.filter_append]
          have h1 : [α].filter (fun β => decide (β ∈ insert α B)) = [α] := by simp
          rw [h1]
          congr 1
          refine List.filter_congr fun β hβ => ?_
          have hβα : β ≠ α := fun h => hαL (h ▸ hβ)
          simp [Finset.mem_insert, hβα]
        rw [hf1, hf2, hfoldl, ← id_add_F]
        funext X
        simp only [Function.comp_apply, Pi.add_apply, id]
      · intro B₁ hB₁ B₂ hB₂ heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hB₁ hB₂
        have h1 : α ∉ B₁ := fun h => hαW' (hB₁ h)
        have h2 : α ∉ B₂ := fun h => hαW' (hB₂ h)
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
        rw [heq]
      · rw [Finset.disjoint_left]
        intro B hB hB'
        rw [Finset.mem_powerset] at hB
        obtain ⟨B', _, rfl⟩ := Finset.mem_image.mp hB'
        exact hαW' (hB (Finset.mem_insert_self α B'))
    · have hWL : ∀ β ∈ W, β ∈ L := by
        intro β hβ
        rcases List.mem_append.mp (hW β hβ) with h | h
        · exact h
        · exact absurd (List.mem_singleton.mp h ▸ hβ) hαW
      rw [hprod, if_neg hαW, Matrix.one_mul, ← ih hndL W hWL]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [Finset.mem_powerset] at hB
      have hαB : α ∉ B := fun h => hαW (hB h)
      have : (L ++ [α]).filter (fun β => decide (β ∈ B)) = L.filter (fun β => decide (β ∈ B)) := by
        rw [List.filter_append]
        have : [α].filter (fun β => decide (β ∈ B)) = [] := by simp [hαB]
        rw [this, List.append_nil]
      rw [this]

lemma FB_eq (η : ℝ) (B : Finset (Loc c.size)) :
    c.FB η B = ((locList c.size).filter (fun α => decide (α ∈ B))).foldl
      (fun acc α => c.F η α ∘ acc) id := by
  unfold Circuit.FB Circuit.ordComp
  congr 2

lemma sum_FB (η : ℝ) (W : Finset (Loc c.size)) :
    ∑ B ∈ W.powerset, c.FB η B =
      Ad (layeredProd (fun α => if α ∈ W then c.gate η α else 1)) := by
  simp only [FB_eq]
  exact expand c η (locList c.size) (locList_nodup c) W (fun α _ => mem_locList c α)

lemma layered_unitary (g : Loc c.size → QOp n) (hg : ∀ α, g α ∈ Matrix.unitaryGroup (Qb n) ℂ) :
    (layeredProd g)ᴴ * layeredProd g = 1 ∧ layeredProd g * (layeredProd g)ᴴ = 1 := by
  have hmem : layeredProd g ∈ Matrix.unitaryGroup (Qb n) ℂ := by
    unfold layeredProd
    apply Submonoid.list_prod_mem
    intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨α, _, rfl⟩ := hx
    exact hg α
  exact ⟨Matrix.mem_unitaryGroup_iff'.mp hmem, Matrix.mem_unitaryGroup_iff.mp hmem⟩

lemma gate_mem_unitary (η : ℝ) (W : Finset (Loc c.size)) (α : Loc c.size) :
    (if α ∈ W then c.gate η α else 1) ∈ Matrix.unitaryGroup (Qb n) ℂ := by
  split_ifs
  · rw [Matrix.mem_unitaryGroup_iff]; exact (gate_unitary c η α).2
  · exact one_mem _

end expand


section tw

variable {n D r : ℕ} (c : Circuit n D r) (Γ : SimpleGraph (Fin n)) (η : ℝ) (m : ℕ)

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma TW_one (W : Finset (Loc c.size)) : c.TW Γ η m W 1 = ∑ B ∈ W.powerset, c.FB η B := by
  unfold Circuit.TW
  simp

lemma bnd_TW_one (W : Finset (Loc c.size)) : Bnd (c.TW Γ η m W 1) 1 := by
  rw [TW_one, sum_FB]
  have hu := layered_unitary c _ (gate_mem_unitary c η W)
  exact bnd_Ad hu.1 hu.2

lemma TW_univ_one : c.TW Γ η m Finset.univ 1 = Ad (c.unitary η) := by
  rw [TW_one, sum_FB]
  unfold Circuit.unitary
  congr 2
  funext α
  simp

lemma TW_univ_zero : c.TW Γ η m Finset.univ 0 = c.Tsmall Γ η m := by
  classical
  unfold Circuit.TW Circuit.Tsmall
  rw [Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h : AllComponentsSmall (c.interactionGraph Γ) B m
  · rw [if_pos h]
    have : c.nu Γ m B = 0 := by
      unfold Circuit.nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro K _ ⟨hK, hmK⟩
      exact absurd (h K hK) (not_lt.mpr hmK)
    rw [this, pow_zero, one_smul]
  · rw [if_neg h]
    have : c.nu Γ m B ≠ 0 := by
      unfold Circuit.nu
      intro h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      apply h
      intro K hK
      by_contra hlt
      exact h0 (Finset.mem_univ K) ⟨hK, not_lt.mp hlt⟩
    rw [Complex.ofReal_zero, zero_pow this, zero_smul]

lemma bnd_TW {a : ℝ} (ha : 0 ≤ a) (hF : ∀ α, Bnd (c.F η α) a) (W : Finset (Loc c.size)) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Bnd (c.TW Γ η m W t) (∑ B : Finset (Loc c.size), a ^ B.card) := by
  unfold Circuit.TW
  have h := bnd_sum W.powerset _ _ (fun B _ => bnd_smul (bnd_FB c ha hF B) ((t : ℂ) ^ c.nu Γ m B))
  refine bnd_mono h ?_
  calc ∑ B ∈ W.powerset, ‖(t : ℂ) ^ c.nu Γ m B‖ * a ^ B.card
      ≤ ∑ B ∈ W.powerset, a ^ B.card := by
        refine Finset.sum_le_sum fun B _ => ?_
        have h1 : ‖(t : ℂ) ^ c.nu Γ m B‖ ≤ 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact pow_le_one₀ ht.1 ht.2
        calc ‖(t : ℂ) ^ c.nu Γ m B‖ * a ^ B.card ≤ 1 * a ^ B.card :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg ha _)
          _ = a ^ B.card := one_mul _
    _ ≤ ∑ B : Finset (Loc c.size), a ^ B.card :=
        Finset.sum_le_univ_sum_of_nonneg fun B => pow_nonneg ha _

end tw


section mainsec

variable {n D r : ℕ} (c : Circuit n D r) (Γ : SimpleGraph (Fin n)) (η : ℝ) (m : ℕ)

local notation "N" => QAlgorithms.traceNorm
local notation "stab" => RandomDimReduction.Channel.stabilize

lemma tn_zero' {κ : Type} [Fintype κ] [DecidableEq κ] : N (0 : Matrix κ κ ℂ) = 0 := by
  have := tn_smul (0 : ℂ) (0 : Matrix κ κ ℂ)
  simpa using this

open Classical in
/-- Mean-value step: `‖T_W(1) − T_W(t)‖ ≤ (1 − t) Ξ M`. -/
lemma diff_bound (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) (hF : ∀ α, Bnd (c.F η α) a)
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ (W' : Finset (Loc c.size)) (s : ℝ) (Y' : Matrix (Qb n × Qb n) (Qb n × Qb n) ℂ),
      s ∈ Set.Icc (0 : ℝ) 1 → N Y' ≤ 1 → N (stab (c.TW Γ η m W' s) Y') ≤ M)
    (W : Finset (Loc c.size)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (Y : Matrix (Qb n × Qb n) (Qb n × Qb n) ℂ) (hY : N Y ≤ 1) :
    N (stab (c.TW Γ η m W 1) Y - stab (c.TW Γ η m W t) Y) ≤ (1 - t) * (c.Xi Γ m a * M) := by
  have hXi0 : 0 ≤ c.Xi Γ m a := Finset.sum_nonneg fun C _ => pow_nonneg ha _
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · subst h1
    rw [sub_self, tn_zero']
    simp
  set D := stab (c.TW Γ η m W 1) Y - stab (c.TW Γ η m W t) Y with hD
  set WD := polW D with hWDdef
  have hWD : (1 - WD * WDᴴ).PosSemidef := one_sub_WWs_psd D
  set T' : ℝ → Map (Qb n) (Qb n) := fun τ => ∑ K ∈ W.powerset.filter
      (fun K => IsConnectedSet (c.interactionGraph Γ) K ∧ m ≤ K.card),
      c.FB η K ∘ c.TW Γ η m (W \ c.closedNbhd Γ W K) τ with hT'
  have hent : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivAt (fun τ => stab (c.TW Γ η m W τ) Y i j) (stab (T' τ) Y i j) τ := by
    intro τ hτ i j
    exact CoherentQLDPC.lemma_11 Γ c η m hm W τ hτ (fun x y => Y (i.1, x) (j.1, y)) i.2 j.2
  set φ : ℝ → ℝ := fun τ => (WDᴴ * stab (c.TW Γ η m W τ) Y).trace.re with hφdef
  set φ' : ℝ → ℝ := fun τ => (WDᴴ * stab (T' τ) Y).trace.re with hφ'def
  have hφ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := by
    intro τ hτ
    have h2 : HasDerivAt (fun τ => (WDᴴ * stab (c.TW Γ η m W τ) Y).trace)
        (WDᴴ * stab (T' τ) Y).trace τ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j _
      exact (hent τ hτ j i).const_mul _
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ h2
  have hcont : ContinuousOn φ (Set.Icc t 1) := by
    intro x hx
    exact (hφ x ⟨le_trans ht.1 hx.1, hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ' h1 hcont
    (fun x hx => hφ x ⟨le_trans ht.1 (le_of_lt hx.1), le_of_lt hx.2⟩)
  have hND : N D = φ 1 - φ t := by
    rw [traceNorm_eq_polW, ← hWDdef]
    simp only [hφdef]
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  have hξI : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht.1 (le_of_lt hξ.1), le_of_lt hξ.2⟩
  have hφ'ξ : φ' ξ ≤ c.Xi Γ m a * M := by
    calc φ' ξ ≤ ‖(WDᴴ * stab (T' ξ) Y).trace‖ := Complex.re_le_norm _
      _ ≤ N (stab (T' ξ) Y) := hold_contr WD _ hWD
      _ ≤ ∑ K ∈ W.powerset.filter
            (fun K => IsConnectedSet (c.interactionGraph Γ) K ∧ m ≤ K.card),
            N (stab (c.FB η K ∘ c.TW Γ η m (W \ c.closedNbhd Γ W K) ξ) Y) := by
          rw [hT']
          simp only
          rw [stab_sum]
          exact tn_sum _ _
      _ ≤ ∑ K ∈ W.powerset.filter
            (fun K => IsConnectedSet (c.interactionGraph Γ) K ∧ m ≤ K.card), a ^ K.card * M := by
          refine Finset.sum_le_sum fun K _ => ?_
          rw [stab_comp]
          exact (bnd_FB c ha hF K _).trans
            (mul_le_mul_of_nonneg_left (hM _ ξ Y hξI hY) (pow_nonneg ha _))
      _ ≤ c.Xi Γ m a * M := by
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ hM0
          unfold Circuit.Xi
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro K hK
            rw [Finset.mem_filter] at hK ⊢
            exact ⟨Finset.mem_univ _, hK.2⟩
          · intro K _ _; exact pow_nonneg ha _
  have h1t : 0 < 1 - t := sub_pos.mpr h1
  have heq : φ 1 - φ t = (1 - t) * φ' ξ := by
    rw [hξeq]; field_simp
  rw [hND, heq]
  exact mul_le_mul_of_nonneg_left hφ'ξ (le_of_lt h1t)

end mainsec

end CQAux39U

open CQAux39T CQAux39U in
theorem solution {n D r : ℕ} (Γ : SimpleGraph (Fin n)) (c : Circuit n D r) (η : ℝ) (m : ℕ)
    (hm : 1 ≤ m) (a : ℝ) (ha : 0 ≤ a) (hF : ∀ α, dnorm (c.F η α) ≤ ENNReal.ofReal a)
    (hXi : c.Xi Γ m a < 1) :
    dnorm (Ad (c.unitary η) - c.Tsmall Γ η m) ≤
      ENNReal.ofReal (c.Xi Γ m a / (1 - c.Xi Γ m a)) := by
  have hFb : ∀ α, Bnd (c.F η α) a := fun α => bnd_of_dnorm (F_smul c η α) ha (hF α)
  set Ξ := c.Xi Γ m a with hΞ
  have hXi0 : 0 ≤ Ξ := Finset.sum_nonneg fun C _ => pow_nonneg ha _
  set K0 : ℝ := ∑ B : Finset (Loc c.size), a ^ B.card with hK0
  have hK00 : 0 ≤ K0 := Finset.sum_nonneg fun B _ => pow_nonneg ha _
  set S : Set ℝ := {x | ∃ (W : Finset (Loc c.size)) (t : ℝ)
      (Y : Matrix (Qb n × Qb n) (Qb n × Qb n) ℂ), t ∈ Set.Icc (0 : ℝ) 1 ∧
        QAlgorithms.traceNorm Y ≤ 1 ∧
        x = QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (c.TW Γ η m W t) Y)}
    with hS
  have hSne : S.Nonempty := ⟨_, ∅, 0, 0, ⟨le_rfl, zero_le_one⟩, by rw [tn_zero']; exact zero_le_one,
    rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨K0, ?_⟩
    rintro x ⟨W, t, Y, ht, hY, rfl⟩
    exact (bnd_TW c Γ η m ha hFb W t ht Y).trans
      (by simpa using mul_le_mul_of_nonneg_left hY hK00)
  set M := sSup S with hMdef
  have hMS : ∀ (W' : Finset (Loc c.size)) (s : ℝ) (Y' : Matrix (Qb n × Qb n) (Qb n × Qb n) ℂ),
      s ∈ Set.Icc (0 : ℝ) 1 → QAlgorithms.traceNorm Y' ≤ 1 →
        QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (c.TW Γ η m W' s) Y') ≤ M :=
    fun W' s Y' hs hY' => le_csSup hSbdd ⟨W', s, Y', hs, hY', rfl⟩
  have hM0 : 0 ≤ M := (tn_nonneg _).trans
    (hMS ∅ 0 0 ⟨le_rfl, zero_le_one⟩ (by rw [tn_zero']; exact zero_le_one))
  have hMle : M ≤ 1 + Ξ * M := by
    refine csSup_le hSne ?_
    rintro x ⟨W, t, Y, ht, hY, rfl⟩
    have hd := diff_bound c Γ η m hm ha hFb M hM0 hMS W t ht Y hY
    have h1 := bnd_TW_one c Γ η m W Y
    set A := RandomDimReduction.Channel.stabilize (c.TW Γ η m W 1) Y
    set B := RandomDimReduction.Channel.stabilize (c.TW Γ η m W t) Y
    calc QAlgorithms.traceNorm B = QAlgorithms.traceNorm (A + (B - A)) := by
          rw [add_sub_cancel]
      _ ≤ QAlgorithms.traceNorm A + QAlgorithms.traceNorm (B - A) := tn_add _ _
      _ = QAlgorithms.traceNorm A + QAlgorithms.traceNorm (A - B) := by rw [tn_sub_comm]
      _ ≤ 1 * 1 + (1 - t) * (Ξ * M) := by
          refine add_le_add (h1.trans (mul_le_mul_of_nonneg_left hY zero_le_one)) hd
      _ ≤ 1 + Ξ * M := by
          have := mul_nonneg hXi0 hM0
          nlinarith [ht.1]
  have hMfinal : Ξ * M ≤ Ξ / (1 - Ξ) := by
    have h1Ξ : 0 < 1 - Ξ := sub_pos.mpr hXi
    have hM1 : M ≤ 1 / (1 - Ξ) := by
      rw [le_div_iff₀ h1Ξ]; nlinarith
    calc Ξ * M ≤ Ξ * (1 / (1 - Ξ)) := mul_le_mul_of_nonneg_left hM1 hXi0
      _ = Ξ / (1 - Ξ) := by rw [mul_one_div]
  show RandomDimReduction.Channel.diamond _ ≤ _
  unfold RandomDimReduction.Channel.diamond
  refine iSup₂_le fun Y hY => ENNReal.ofReal_le_ofReal ?_
  have hY' : QAlgorithms.traceNorm Y ≤ 1 := (tn_congr_inst _ _ Y).trans_le hY
  rw [← TW_univ_one c Γ η m, ← TW_univ_zero c Γ η m, stab_sub]
  have hd := diff_bound c Γ η m hm ha hFb M hM0 hMS Finset.univ 0 ⟨le_rfl, zero_le_one⟩ Y hY'
  rw [sub_zero, one_mul] at hd
  calc _ = QAlgorithms.traceNorm (RandomDimReduction.Channel.stabilize (c.TW Γ η m Finset.univ 1) Y -
        RandomDimReduction.Channel.stabilize (c.TW Γ η m Finset.univ 0) Y) := tn_congr_inst _ _ _
    _ ≤ Ξ * M := hd
    _ ≤ Ξ / (1 - Ξ) := hMfinal
