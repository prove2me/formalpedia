-- Prove2me | solution 1 for DeFinettiAnyDist.corollary_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:17:12.743824+00:00
-- url     : https://prove2.me/submissions/43a70cd7-87c7-49dc-863c-61e33b45f0ae
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting
import Definitions.hex_d6.hex_7f.Def_DeFinettiAnyDist_Channels
import Definitions.hex_c7.hex_b0.Def_DeFinettiAnyDist_ChannelSetting
import Theorems.hex_5b.hex_f5.Thm_DeFinettiAnyDist_theorem_3

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

open DeFinettiAnyDist

namespace W62


section Sch

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_cfc_herm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : ℝ → ℝ) :
    (cfc h H).trace = ∑ i, ((h (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq h]
  unfold IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose]
  have hU : (star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (hH.eigenvectorUnitary).2
  rw [← Matrix.star_eq_conjTranspose, hU, Matrix.one_mul, trace_diagonal]
  rfl

lemma schatten_herm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (p : ENNReal) (hp : p ≠ ⊤)
    (hp0 : 0 < p.toReal) :
    WHMultiplicativity.schattenNorm p H = (∑ i, |hH.eigenvalues i| ^ p.toReal) ^ (1 / p.toReal) := by
  unfold WHMultiplicativity.schattenNorm
  rw [if_neg hp]
  congr 1
  have hHH : Hᴴ * H = cfc (fun x : ℝ => x ^ 2) H := by
    rw [cfc_pow_id H 2 hH.isSelfAdjoint, hH.eq, sq]
  rw [hHH]
  rw [← cfc_comp (g := fun x : ℝ => x ^ (p.toReal / 2)) (f := fun x : ℝ => x ^ 2) (a := H)
    (ha := hH.isSelfAdjoint)
    (hg := (Real.continuous_rpow_const (by positivity)).continuousOn)
    (hf := (continuous_pow 2).continuousOn)]
  rw [trace_cfc_herm hH]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.ofReal_re]
  simp only [Function.comp]
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

lemma onb_trace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    ∑ i, star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)) = A.trace := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem (hH.eigenvectorUnitary).2
  have hb : ∀ i a, (hH.eigenvectorBasis i) a = U a i := fun i a => by
    rw [hU, IsHermitian.eigenvectorUnitary_apply]
  have : ∑ i, star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)) =
      (star U * A * U).trace := by
    simp only [trace, diag, mul_apply, dotProduct, mulVec, Pi.star_apply, star_apply]
    apply Finset.sum_congr rfl; intro i _
    simp_rw [hb, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    ring
  rw [this, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]

lemma psd_quad {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧ (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
  rw [Complex.nonneg_iff] at h
  exact ⟨h.1, h.2.symm⟩

/-- `‖P - Q‖₁ ≤ Tr P + Tr Q` for positive semidefinite `P, Q`. -/
lemma trace_norm_sub_psd_le {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    WHMultiplicativity.schattenNorm 1 (P - Q) ≤ P.trace.re + Q.trace.re := by
  have hH : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  rw [schatten_herm hH 1 (by simp) (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  set b := hH.eigenvectorBasis with hb
  set a : ι → ℝ := fun i => (star ⇑(b i) ⬝ᵥ (P *ᵥ ⇑(b i))).re with ha
  set c : ι → ℝ := fun i => (star ⇑(b i) ⬝ᵥ (Q *ᵥ ⇑(b i))).re with hc
  have ha0 : ∀ i, 0 ≤ a i := fun i => (psd_quad hP _).1
  have hc0 : ∀ i, 0 ≤ c i := fun i => (psd_quad hQ _).1
  have hsa : ∑ i, a i = P.trace.re := by
    have h2 := congrArg Complex.re (onb_trace hH P)
    rw [Complex.re_sum] at h2
    simpa [ha] using h2
  have hsc : ∑ i, c i = Q.trace.re := by
    have h2 := congrArg Complex.re (onb_trace hH Q)
    rw [Complex.re_sum] at h2
    simpa [hc] using h2
  have hlv : ∀ i, hH.eigenvalues i = a i - c i := by
    intro i
    rw [hH.eigenvalues_eq i]
    rw [Matrix.sub_mulVec, dotProduct_sub]
    simp only [RCLike.re_to_complex, Complex.sub_re, ha, hc, hb]
  calc ∑ i, |hH.eigenvalues i| ≤ ∑ i, (a i + c i) := by
        apply Finset.sum_le_sum; intro i _
        rw [hlv i, abs_le]; constructor <;> nlinarith [ha0 i, hc0 i]
    _ = P.trace.re + Q.trace.re := by rw [Finset.sum_add_distrib, hsa, hsc]

lemma psd_trace_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  simp only [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1)

end Sch

section Chan

open scoped MatrixMap

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

lemma kron_sub_smul_apply {C : Type*} [Fintype C] [DecidableEq C] (M N : MatrixMap A B ℂ) (c : ℂ)
    (L : MatrixMap C C ℂ) (ρ : Matrix (A × C) (A × C) ℂ) :
    ((M - c • N) ⊗ₖₘ L) ρ = (M ⊗ₖₘ L) ρ - c • (N ⊗ₖₘ L) ρ := by
  ext ⟨b1, d1⟩ ⟨b2, d2⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, MatrixMap.kron_def, MatrixMap.kron_def, MatrixMap.kron_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro c1 _
  apply Finset.sum_congr rfl; intro c2 _
  ring

/-- If `(1 - ε) 𝒩 ≤_CP ℳ` with `𝒩` a channel and `ℳ` trace preserving, then
`‖𝒩 - ℳ‖_⋄ ≤ 2ε`. -/
theorem diamond_of_CPLE (N M : MatrixMap A B ℂ) (hN : IsChannel N) (hM : M.IsTracePreserving)
    (ε : ℝ) (h : CPLE (((1 - ε : ℝ) : ℂ) • N) M) : DiamondLE (N - M) (2 * ε) := by
  intro ρ hρ
  have hidTP : MatrixMap.IsTracePreserving (LinearMap.id : MatrixMap A A ℂ) := MatrixMap.IsTracePreserving.id
  set X := (N ⊗ₖₘ (LinearMap.id : MatrixMap A A ℂ)) ρ with hXdef
  set Y := (M ⊗ₖₘ (LinearMap.id : MatrixMap A A ℂ)) ρ with hYdef
  have hX : X.PosSemidef := (hN.1.of_Fintype A) hρ.1
  have hXt : X.trace = 1 := by rw [hXdef, (hN.2.kron hidTP) ρ]; exact hρ.2
  have hYt : Y.trace = 1 := by rw [hYdef, (hM.kron hidTP) ρ]; exact hρ.2
  have hZ : (Y - ((1 - ε : ℝ) : ℂ) • X).PosSemidef := by
    have := (h.of_Fintype A) hρ.1
    rwa [kron_sub_smul_apply] at this
  have hdiff : ((N - M) ⊗ₖₘ (LinearMap.id : MatrixMap A A ℂ)) ρ =
      ((ε : ℝ) : ℂ) • X - (Y - ((1 - ε : ℝ) : ℂ) • X) := by
    have h1 := kron_sub_smul_apply N M 1 (LinearMap.id : MatrixMap A A ℂ) ρ
    rw [one_smul] at h1
    rw [h1]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, X, Y]
    push_cast; ring
  rw [hdiff]
  have htZ : (Y - ((1 - ε : ℝ) : ℂ) • X).trace.re = ε := by
    rw [Matrix.trace_sub, Matrix.trace_smul, hXt, hYt]
    simp
  have hε : 0 ≤ ε := by rw [← htZ]; exact psd_trace_re_nonneg hZ
  have hεX : (((ε : ℝ) : ℂ) • X).PosSemidef := hX.smul (by exact_mod_cast hε)
  calc WHMultiplicativity.schattenNorm 1 (((ε : ℝ) : ℂ) • X - (Y - ((1 - ε : ℝ) : ℂ) • X))
      ≤ (((ε : ℝ) : ℂ) • X).trace.re + (Y - ((1 - ε : ℝ) : ℂ) • X).trace.re :=
        trace_norm_sub_psd_le hεX hZ
    _ = 2 * ε := by
        rw [htZ, Matrix.trace_smul, hXt]
        simp; ring

lemma diamondLE_mono {Λ : MatrixMap A B ℂ} {c c' : ℝ} (h : DiamondLE Λ c) (hc : c ≤ c') :
    DiamondLE Λ c' := fun ρ hρ => (h ρ hρ).trans hc

/-- A mixture of trace-preserving maps is trace preserving. -/
lemma mixMap_TP {A' B' : Type*} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (E : Ω → MatrixMap A' B' ℂ) (hE : ∀ ω, (E ω).IsTracePreserving) (hint : MapIntegrable ν E) :
    (mixMap ν E).IsTracePreserving := by
  intro X
  show (∑ i, ∑ j, X i j • matInt ν (fun ω => E ω (Matrix.single i j 1))).trace = X.trace
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have htr : ∀ i j, (matInt ν (fun ω => E ω (Matrix.single i j 1))).trace =
      if i = j then 1 else 0 := by
    intro i j
    have h1 : (matInt ν (fun ω => E ω (Matrix.single i j 1))).trace =
        ∫ ω, (E ω (Matrix.single i j 1)).trace ∂ν := by
      simp only [Matrix.trace, Matrix.diag, matInt, Matrix.of_apply]
      rw [integral_finsetSum]
      intro b _; exact hint i j b b
    rw [h1]
    simp_rw [hE _ _]
    by_cases hij : i = j
    · subst hij; simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne _ _ _ hij, hij]
  simp_rw [htr]
  simp [Matrix.trace]

/-- The tensor power of a trace-preserving map is trace preserving. -/
lemma chanPow_TP {k : ℕ} (Φ : MatrixMap A B ℂ) (hΦ : Φ.IsTracePreserving) :
    (chanPow k Φ).IsTracePreserving := by
  intro X
  show (∑ i, ∑ j, X i j • siteKron (fun t => Φ (Matrix.single (i t) (j t) 1))).trace = X.trace
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have htr : ∀ i j : Fin k → A, (siteKron (fun t => Φ (Matrix.single (i t) (j t) 1))).trace =
      if i = j then 1 else 0 := by
    intro i j
    have h1 : (siteKron (fun t => Φ (Matrix.single (i t) (j t) 1))).trace =
        ∏ t, (Φ (Matrix.single (i t) (j t) 1)).trace := by
      simp only [Matrix.trace, Matrix.diag, siteKron, Matrix.of_apply]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [h1]
    simp_rw [hΦ _]
    by_cases hij : i = j
    · subst hij; simp [Matrix.trace_single_eq_same]
    · rw [if_neg hij]
      obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
        by_contra hc; push Not at hc; exact hij (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.trace_single_eq_of_ne _ _ _ ht)
  simp_rw [htr]
  simp [Matrix.trace]

end Chan




section Reduced

open scoped MatrixMap MatrixOrder

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `X ↦ X ⊗ₖ C` as a matrix map. -/
noncomputable def kronConst {d : Type*} [Fintype d] (C : Matrix d d ℂ) : MatrixMap A (A × d) ℂ where
  toFun X := X ⊗ₖ C
  map_add' X Y := Matrix.add_kronecker X Y C
  map_smul' c X := by simp [Matrix.smul_kronecker]

lemma kronConst_CP {d : Type*} [Fintype d] [DecidableEq d] {C : Matrix d d ℂ} (hC : C.PosSemidef) :
    (kronConst (A := A) C).IsCompletelyPositive := by
  unfold kronConst
  exact MatrixMap.kron_kronecker_const hC

/-- Partial trace over the second factor as a sum of conjugations. -/
noncomputable def ptrR (a b : Type*) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    MatrixMap (a × b) a ℂ :=
  ∑ x : b, MatrixMap.conj (Matrix.of fun (i : a) (p : a × b) => if p = (i, x) then (1 : ℂ) else 0)

lemma ptrR_apply {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : Matrix (a × b) (a × b) ℂ) : ptrR a b M = ptraceR M := by
  ext i j
  rw [ptrR, LinearMap.sum_apply, Matrix.sum_apply]
  simp only [ptraceR, Matrix.of_apply]
  apply Finset.sum_congr rfl; intro x _
  simp only [MatrixMap.conj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply,
    conjTranspose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp

lemma ptrR_CP {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (ptrR a b).IsCompletelyPositive :=
  MatrixMap.IsCompletelyPositive.finset_sum (fun x => MatrixMap.conj_isCompletelyPositive _)

lemma trace_ptraceLast' {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ} (hkn : k ≤ n)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) : (ptraceLast hkn M).trace = M.trace := by
  unfold ptraceLast
  have h1 : ∀ N : Matrix ((Fin k → α) × (Fin (n - k) → α)) ((Fin k → α) × (Fin (n - k) → α)) ℂ,
      (ptraceR N).trace = N.trace := by
    intro N; simp only [trace, diag, ptraceR, Matrix.of_apply, Fintype.sum_prod_type]
  rw [h1]
  simp only [trace, diag, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp (siteSplit α k n hkn).symm (fun p => M p p)

lemma trace_tpow {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ) (X : Matrix α α ℂ) :
    (tpow m X).trace = X.trace ^ m := by
  have : X.trace ^ m = ∏ _t : Fin m, ∑ a, X a a := by rw [Fin.prod_const]; rfl
  rw [this, Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

lemma trace_tau {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] : (tau α).trace = 1 := by
  simp only [tau, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem reducedChannel_isChannel [Nonempty A] {k n : ℕ} (hkn : k ≤ n)
    (N : MatrixMap (Fin n → A) (Fin n → B) ℂ) (hN : IsChannel N) :
    IsChannel (reducedChannel hkn N) := by
  have hτ : (tpow (n - k) (tau A)).PosSemidef := by
    have h1 : tau A = ((Fintype.card A : ℝ)⁻¹ : ℝ) • (1 : Matrix A A ℂ) := by
      unfold tau; ext i j; simp [Matrix.smul_apply]
    have hpsd : (tau A).PosSemidef := by
      unfold tau
      exact Matrix.PosSemidef.one.smul (by positivity)
    obtain ⟨S, hS⟩ : ∃ S : Matrix A A ℂ, tau A = S * Sᴴ := by
      refine ⟨CFC.sqrt (tau A), ?_⟩
      have h0 : 0 ≤ tau A := hpsd.nonneg
      rw [(CFC.sqrt_nonneg (tau A)).posSemidef.1.eq, CFC.sqrt_mul_sqrt_self (tau A)]
    have hmul : ∀ (X Y : Matrix A A ℂ), tpow (n - k) X * tpow (n - k) Y = tpow (n - k) (X * Y) := by
      intro X Y
      ext i j
      simp only [mul_apply, tpow, Matrix.of_apply]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.prod_mul_distrib]
    have hH : ∀ X : Matrix A A ℂ, (tpow (n - k) X)ᴴ = tpow (n - k) Xᴴ := by
      intro X; ext i j; simp only [conjTranspose_apply, tpow, Matrix.of_apply, star_prod]
    rw [hS, ← hmul, ← hH]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  set P1 : MatrixMap (Fin k → A) (Fin n → A) ℂ :=
    MatrixMap.submatrix ℂ (siteSplit A k n hkn) ∘ₗ kronConst (tpow (n - k) (tau A)) with hP1
  set P3 : MatrixMap (Fin n → B) (Fin k → B) ℂ :=
    ptrR (Fin k → B) (Fin (n - k) → B) ∘ₗ MatrixMap.submatrix ℂ (siteSplit B k n hkn).symm with hP3
  have heq : reducedChannel hkn N = P3 ∘ₗ N ∘ₗ P1 := by
    apply LinearMap.ext; intro X
    simp only [LinearMap.comp_apply, hP1, hP3, ptrR_apply, MatrixMap.submatrix_apply]
    show ptraceLast hkn (N (kronSites hkn X (tpow (n - k) (tau A)))) = _
    unfold ptraceLast kronSites
    simp only [Matrix.reindex_apply, Equiv.symm_symm]
    rfl
  refine ⟨?_, ?_⟩
  · rw [heq]
    apply MatrixMap.IsCompletelyPositive.comp
    · apply MatrixMap.IsCompletelyPositive.comp
      · exact MatrixMap.IsCompletelyPositive.comp (kronConst_CP hτ)
          (MatrixMap.IsCompletelyPositive.submatrix _)
      · exact hN.1
    · exact MatrixMap.IsCompletelyPositive.comp (MatrixMap.IsCompletelyPositive.submatrix _) ptrR_CP
  · intro X
    show (ptraceLast hkn (N (kronSites hkn X (tpow (n - k) (tau A))))).trace = X.trace
    rw [trace_ptraceLast', hN.2]
    have h1 : (kronSites hkn X (tpow (n - k) (tau A))).trace =
        (X ⊗ₖ tpow (n - k) (tau A)).trace := by
      unfold kronSites
      simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      exact Equiv.sum_comp (siteSplit A k n hkn) (fun q => (X ⊗ₖ tpow (n - k) (tau A)) q q)
    rw [h1, Matrix.trace_kronecker, trace_tpow, trace_tau, one_pow, mul_one]

end Reduced


end W62

/-- **Corollary 4** (Diamond-norm exponential de Finetti; arXiv:2609.40343v1, Corollary 4, p. 39).
Under the assumptions of Theorem 3 (`1 ≤ r ≤ k ≤ n`, `𝒩^{(n)}` permutation-covariant and
no-signalling), there are a probability measure `ν_{nkr}` on `CPTP(A, B)` and channels
`ℰ^{(k,r)}_Φ`, `(k r)`-almost-iid along `Φ`, with
`‖Tr_{n-k} 𝒩^{(n)} - ∫ ℰ^{(k,r)}_Φ dν_{nkr}(Φ)‖_⋄ ≤
  8(n + 1)^{(3d_A²d_B² - 2)/2} exp[-((r + 1)/2) ln(n r²/(2 d_A⁴ k³))]` (182). -/
theorem solution (dA dB n k r : ℕ) (hdA : 1 ≤ dA) (hdB : 1 ≤ dB) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hkn : k ≤ n) (N : MatrixMap (Fin n → Fin dA) (Fin n → Fin dB) ℂ) (hN : IsChannel N)
    (hcov : IsPermCovariant N) (hns : IsNoSignalling N) :
    ∃ (ν : Measure (Channel (Fin dA) (Fin dB)))
      (ℰ : Channel (Fin dA) (Fin dB) → MatrixMap (Fin k → Fin dA) (Fin k → Fin dB) ℂ),
      IsProbabilityMeasure ν ∧
      (∀ Φ : Channel (Fin dA) (Fin dB), IsChannel (ℰ Φ) ∧ IsAlmostIIDChannel k r Φ.1 (ℰ Φ)) ∧
      MapIntegrable ν ℰ ∧
      DiamondLE (reducedChannel hkn N - mixMap ν ℰ)
        (8 * ((n : ℝ) + 1) ^ ((3 * (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 - 2) / 2) *
          Real.exp (-(((r : ℝ) + 1) / 2) *
            Real.log ((n : ℝ) * (r : ℝ) ^ 2 / (2 * (dA : ℝ) ^ 4 * (k : ℝ) ^ 3)))) := by
  haveI : Nonempty (Fin dA) := ⟨⟨0, hdA⟩⟩
  obtain ⟨ν, ℰ, ε, hν, hℰ, hint, hε, hcp⟩ :=
    theorem_3 dA dB n k r hdA hdB hr hrk hkn N hN hcov hns
  refine ⟨ν, ℰ, hν, hℰ, hint, ?_⟩
  haveI := hν
  have hTP := W62.mixMap_TP ν ℰ (fun Φ => (hℰ Φ).1.2) hint
  apply W62.diamondLE_mono
    (W62.diamond_of_CPLE _ _ (W62.reducedChannel_isChannel hkn N hN) hTP ε hcp)
  have hexp : (3 * (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 - 2) / 2 = 3 * (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 / 2 - 1 := by
    ring
  have e : 8 * ((n : ℝ) + 1) ^ ((3 * (dA : ℝ) ^ 2 * (dB : ℝ) ^ 2 - 2) / 2) *
      Real.exp (-(((r : ℝ) + 1) / 2) *
        Real.log ((n : ℝ) * (r : ℝ) ^ 2 / (2 * (dA : ℝ) ^ 4 * (k : ℝ) ^ 3))) =
      2 * expChanBound dA dB n k r := by
    unfold expChanBound
    rw [hexp]
    ring
  rw [e]
  linarith
