-- Prove2me | solution 1 for GaussConstCopies.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:37.718416+00:00
-- url     : https://prove2.me/submissions/e49bb3e9-1161-46bd-aa74-1a6a27e11733

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest
import Theorems.hex_fa.hex_0f.Thm_GaussConstCopies_lemma_3_2

open GaussConstCopies
open scoped ComplexConjugate

namespace L32

variable {α β : Type*}

lemma inner_eq (f g : Ell2 α) : inner ℂ f g = ∑' a, conj (f a) * g a := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun a => ?_
  exact RCLike.inner_apply' _ _

lemma summable_inner' (f g : Ell2 α) : Summable fun a => conj (f a) * g a := by
  have := lp.summable_inner (𝕜 := ℂ) f g
  refine this.congr fun a => ?_
  exact RCLike.inner_apply' _ _

lemma summable_norm_mul (f g : Ell2 α) : Summable fun a => ‖f a‖ * ‖g a‖ := by
  have hf := (memℓp_two_iff _).1 f.2
  have hg := (memℓp_two_iff _).1 g.2
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) ((hf.add hg).div_const 2)
  have := sq_nonneg (‖f a‖ - ‖g a‖)
  show ‖f a‖ * ‖g a‖ ≤ (‖(f : α → ℂ) a‖ ^ 2 + ‖(g : α → ℂ) a‖ ^ 2) / 2
  nlinarith

lemma inner_reindexVec (e : α ≃ β) (f g : Ell2 β) :
    inner ℂ (reindexVec e f) (reindexVec e g) = inner ℂ f g := by
  rw [inner_eq, inner_eq]
  exact e.tsum_eq (fun b => conj (f b) * g b)

lemma inner_tensorVec {γ δ : Type*} (u u' : Ell2 γ) (v v' : Ell2 δ) :
    inner ℂ (tensorVec u v) (tensorVec u' v') = inner ℂ u u' * inner ℂ v v' := by
  rw [inner_eq, inner_eq, inner_eq]
  have h1 : Summable fun a => ‖conj (u a) * u' a‖ := by
    simpa [norm_mul] using summable_norm_mul u u'
  have h2 : Summable fun b => ‖conj (v b) * v' b‖ := by
    simpa [norm_mul] using summable_norm_mul v v'
  rw [tsum_mul_tsum_of_summable_norm h1 h2]
  refine tsum_congr fun p => ?_
  show conj (u p.1 * v p.2) * (u' p.1 * v' p.2) = _
  rw [map_mul]
  ring

variable {ι : Type*}

lemma emb12_apply (u : Ell2 (ι × ι)) (v : Ell2 ι) (x : ι × ι × ι) :
    emb12 u v x = u (x.1, x.2.1) * v x.2.2 := rfl

lemma emb13_apply (u : Ell2 (ι × ι)) (v : Ell2 ι) (x : ι × ι × ι) :
    emb13 u v x = u (x.1, x.2.2) * v x.2.1 := rfl

lemma emb23_apply (u : Ell2 (ι × ι)) (v : Ell2 ι) (x : ι × ι × ι) :
    emb23 u v x = u (x.2.1, x.2.2) * v x.1 := rfl

lemma tpow3_apply (ψ : Ell2 ι) (x : ι × ι × ι) :
    tpow3 ψ x = ψ x.1 * (ψ x.2.1 * ψ x.2.2) := rfl

lemma tensorVec_apply {γ δ : Type*} (u : Ell2 γ) (v : Ell2 δ) (x : γ × δ) :
    tensorVec u v x = u x.1 * v x.2 := rfl

lemma inner_emb12 (u u' : Ell2 (ι × ι)) (v v' : Ell2 ι) :
    inner ℂ (emb12 u v) (emb12 u' v') = inner ℂ u u' * inner ℂ v v' := by
  unfold emb12
  rw [inner_reindexVec, inner_tensorVec]

lemma inner_emb13 (u u' : Ell2 (ι × ι)) (v v' : Ell2 ι) :
    inner ℂ (emb13 u v) (emb13 u' v') = inner ℂ u u' * inner ℂ v v' := by
  unfold emb13
  rw [inner_reindexVec, inner_tensorVec]

lemma inner_emb23 (u u' : Ell2 (ι × ι)) (v v' : Ell2 ι) :
    inner ℂ (emb23 u v) (emb23 u' v') = inner ℂ u u' * inner ℂ v v' := by
  unfold emb23
  rw [inner_reindexVec, inner_tensorVec]

lemma tpow3_eq_emb12 (ψ : Ell2 ι) : tpow3 ψ = emb12 (tensorVec ψ ψ) ψ := by
  ext x
  rw [tpow3_apply, emb12_apply, tensorVec_apply]
  ring

lemma tpow3_eq_emb13 (ψ : Ell2 ι) : tpow3 ψ = emb13 (tensorVec ψ ψ) ψ := by
  ext x
  rw [tpow3_apply, emb13_apply, tensorVec_apply]
  ring

lemma tpow3_eq_emb23 (ψ : Ell2 ι) : tpow3 ψ = emb23 (tensorVec ψ ψ) ψ := by
  ext x
  rw [tpow3_apply, emb23_apply, tensorVec_apply]
  ring

/-- Two continuous linear functionals on `ℓ²` that agree on all basis vectors agree. -/
lemma clm_ext_single [DecidableEq α] (F G : Ell2 α →L[ℂ] ℂ)
    (h : ∀ (a : α) (c : ℂ), F (lp.single 2 a c) = G (lp.single 2 a c)) : F = G := by
  ext Y
  have hY := lp.hasSum_single (p := (2 : ENNReal)) (by norm_num) Y
  have h1 := hY.mapL F
  have h2 := hY.mapL G
  simp only [h] at h1
  exact h1.unique h2

lemma inner_selfAdj {γ : Type*} (P : Ell2 γ →L[ℂ] Ell2 γ) (hsa : IsSelfAdjoint P)
    (u w : Ell2 γ) : inner ℂ u (P w) = inner ℂ (P u) w := by
  have := ContinuousLinearMap.adjoint_inner_right P u w
  rw [hsa.adjoint_eq] at this
  exact this

lemma single_eq_emb12 [DecidableEq ι] (a : ι × ι × ι) (c : ℂ) :
    lp.single 2 a c = emb12 (lp.single 2 (a.1, a.2.1) c) (lp.single 2 a.2.2 (1 : ℂ)) := by
  ext x
  rw [emb12_apply]
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨a1, a2, a3⟩ := a
  simp only [lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : x1 = a1 <;> by_cases h2 : x2 = a2 <;> by_cases h3 : x3 = a3 <;> simp [h1, h2, h3]

lemma single_eq_emb13 [DecidableEq ι] (a : ι × ι × ι) (c : ℂ) :
    lp.single 2 a c = emb13 (lp.single 2 (a.1, a.2.2) c) (lp.single 2 a.2.1 (1 : ℂ)) := by
  ext x
  rw [emb13_apply]
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨a1, a2, a3⟩ := a
  simp only [lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : x1 = a1 <;> by_cases h2 : x2 = a2 <;> by_cases h3 : x3 = a3 <;> simp [h1, h2, h3]

lemma single_eq_emb23 [DecidableEq ι] (a : ι × ι × ι) (c : ℂ) :
    lp.single 2 a c = emb23 (lp.single 2 (a.2.1, a.2.2) c) (lp.single 2 a.1 (1 : ℂ)) := by
  ext x
  rw [emb23_apply]
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨a1, a2, a3⟩ := a
  simp only [lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : x1 = a1 <;> by_cases h2 : x2 = a2 <;> by_cases h3 : x3 = a3 <;> simp [h1, h2, h3]

variable (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι))

lemma inner_P12 (hsa : IsSelfAdjoint P) (L : ThreeCopyLift P)
    (u : Ell2 (ι × ι)) (v : Ell2 ι) (Y : Ell2 (ι × ι × ι)) :
    inner ℂ (emb12 u v) (L.P12 Y) = inner ℂ (emb12 (P u) v) Y := by
  classical
  have key := clm_ext_single ((innerSL ℂ (emb12 u v)).comp L.P12) (innerSL ℂ (emb12 (P u) v))
    (fun a c => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [single_eq_emb12, L.h12, inner_emb12, inner_emb12, inner_selfAdj P hsa])
  have := congrArg (fun F => F Y) key
  simpa using this

lemma inner_P13 (hsa : IsSelfAdjoint P) (L : ThreeCopyLift P)
    (u : Ell2 (ι × ι)) (v : Ell2 ι) (Y : Ell2 (ι × ι × ι)) :
    inner ℂ (emb13 u v) (L.P13 Y) = inner ℂ (emb13 (P u) v) Y := by
  classical
  have key := clm_ext_single ((innerSL ℂ (emb13 u v)).comp L.P13) (innerSL ℂ (emb13 (P u) v))
    (fun a c => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [single_eq_emb13, L.h13, inner_emb13, inner_emb13, inner_selfAdj P hsa])
  have := congrArg (fun F => F Y) key
  simpa using this

lemma inner_P23 (hsa : IsSelfAdjoint P) (L : ThreeCopyLift P)
    (u : Ell2 (ι × ι)) (v : Ell2 ι) (Y : Ell2 (ι × ι × ι)) :
    inner ℂ (emb23 u v) (L.P23 Y) = inner ℂ (emb23 (P u) v) Y := by
  classical
  have key := clm_ext_single ((innerSL ℂ (emb23 u v)).comp L.P23) (innerSL ℂ (emb23 (P u) v))
    (fun a c => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [single_eq_emb23, L.h23, inner_emb23, inner_emb23, inner_selfAdj P hsa])
  have := congrArg (fun F => F Y) key
  simpa using this

/-- The partial contraction `w_a = ∑_b conj(ψ_b) Φ(a, b)`. -/
noncomputable def wv (Φ : Ell2 (ι × ι)) (ψ : Ell2 ι) (a : ι) : ℂ := ∑' b, conj (ψ b) * Φ (a, b)

lemma summable_fiber_sq (Φ : Ell2 (ι × ι)) (a : ι) : Summable fun b => ‖Φ (a, b)‖ ^ 2 :=
  ((memℓp_two_iff _).1 Φ.2).prod_factor a

lemma summable_fiber_mul (Φ : Ell2 (ι × ι)) (ψ : Ell2 ι) (a : ι) :
    Summable fun b => ‖Φ (a, b)‖ * ‖ψ b‖ := by
  have hf := summable_fiber_sq Φ a
  have hg := (memℓp_two_iff _).1 ψ.2
  refine Summable.of_nonneg_of_le (fun b => by positivity) (fun b => ?_) ((hf.add hg).div_const 2)
  have := sq_nonneg (‖Φ (a, b)‖ - ‖ψ b‖)
  show ‖Φ (a, b)‖ * ‖ψ b‖ ≤ (‖Φ (a, b)‖ ^ 2 + ‖(ψ : ι → ℂ) b‖ ^ 2) / 2
  nlinarith

/-- The triple sum that every cross term reduces to. -/
lemma tsum_triple (Φ1 Φ2 : Ell2 (ι × ι)) (ψ : Ell2 ι)
    (hf : Summable fun x : ι × ι × ι =>
      (conj (Φ1 (x.1, x.2.1)) * ψ x.2.1) * (conj (ψ x.2.2) * Φ2 (x.1, x.2.2))) :
    ∑' x : ι × ι × ι, (conj (Φ1 (x.1, x.2.1)) * ψ x.2.1) * (conj (ψ x.2.2) * Φ2 (x.1, x.2.2)) =
      ∑' a, conj (wv Φ1 ψ a) * wv Φ2 ψ a := by
  rw [hf.tsum_prod]
  refine tsum_congr fun a => ?_
  have hA : Summable fun b => ‖conj (Φ1 (a, b)) * ψ b‖ := by
    simpa [norm_mul] using summable_fiber_mul Φ1 ψ a
  have hB : Summable fun c => ‖conj (ψ c) * Φ2 (a, c)‖ := by
    simpa [norm_mul, mul_comm] using summable_fiber_mul Φ2 ψ a
  rw [← tsum_mul_tsum_of_summable_norm hA hB]
  congr 1
  unfold wv
  rw [Complex.conj_tsum]
  refine tsum_congr fun b => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

lemma coord_eq_inner [DecidableEq α] (g : Ell2 α) (a : α) :
    g a = inner ℂ (lp.single 2 a (1 : ℂ)) g := by
  rw [inner_eq, tsum_eq_single a]
  · simp
  · intro b hb
    simp [lp.single_apply, Pi.single_apply, hb]

lemma ketRight_apply (ψ : Ell2 ι) (x : Ell2 ι) : ketRight ψ x = tensorVec x ψ := rfl

lemma adjoint_ketRight_apply (ψ : Ell2 ι) (Φ : Ell2 (ι × ι)) (a : ι) :
    (ContinuousLinearMap.adjoint (ketRight ψ) Φ) a = wv Φ ψ a := by
  classical
  rw [coord_eq_inner, ContinuousLinearMap.adjoint_inner_right, ketRight_apply, inner_eq]
  unfold wv
  have hinj : Function.Injective (fun b : ι => (a, b)) := fun b b' h => (Prod.mk.inj h).2
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun b => ?_
    simp [tensorVec_apply]
  · intro x hx
    refine ⟨x.2, ?_⟩
    obtain ⟨x1, x2⟩ := x
    by_contra hne
    apply hx
    have : x1 ≠ a := fun h => hne (by simp [h])
    simp [tensorVec_apply, lp.single_apply, Pi.single_apply, this]

end L32

namespace L33

lemma spec_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (α : ℝ) (hα1 : α ≤ 1)
    (hspec : spectrum ℂ T ⊆ gapSet α) (x : E) :
    (1 + α) * RCLike.re (inner ℂ (T x) x) - α * RCLike.re (inner ℂ x x) ≤
      RCLike.re (inner ℂ (T (T x)) x) := by
  have h0 : 0 ≤ cfc (fun r : ℝ => r * r - (1 + α) * r + α) T := by
    apply cfc_nonneg
    intro r hr
    have hr' : (algebraMap ℝ ℂ r) ∈ spectrum ℂ T := (spectrum.algebraMap_mem_iff ℂ).mpr hr
    rcases hspec hr' with ⟨s, hs, hsr⟩ | h1
    · have hsr' : s = r := by
        have : (s : ℂ) = (r : ℂ) := hsr
        exact_mod_cast this
      subst hsr'
      nlinarith [hs.1, hs.2]
    · have h1' : (r : ℂ) = 1 := h1
      have : r = 1 := by exact_mod_cast h1'
      subst this
      nlinarith
  have h1 : cfc (fun r : ℝ => r * r - (1 + α) * r + α) T = T * T - (1 + α) • T + α • 1 := by
    rw [cfc_add (a := T) (fun r : ℝ => r * r - (1 + α) * r) (fun _ => α),
      cfc_sub (fun r : ℝ => r * r) (fun r => (1 + α) * r) T,
      cfc_mul (fun r : ℝ => r) (fun r : ℝ => r) T, cfc_const_mul (1 + α) (fun r : ℝ => r) T,
      cfc_id' ℝ T, cfc_const α T, Algebra.algebraMap_eq_smul_one]
  rw [h1, ContinuousLinearMap.nonneg_iff_isPositive] at h0
  have h2 := h0.2 x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply] at h2
  have e : (T * T - (1 + α) • T + α • (1 : E →L[ℂ] E)) x =
      T (T x) - ((1 + α : ℝ) : ℂ) • T x + ((α : ℝ) : ℂ) • x := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [e, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
    Complex.conj_ofReal] at h2
  simp only [map_add, map_sub, RCLike.re_to_complex, Complex.re_ofReal_mul] at h2 ⊢
  linarith


variable {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι))

lemma isSelfAdjoint_P12 (hsa : IsSelfAdjoint P) (L : ThreeCopyLift P) : IsSelfAdjoint L.P12 := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro X Y
  have key := L32.clm_ext_single ((innerSL ℂ Y).comp L.P12) (innerSL ℂ (L.P12 Y))
    (fun a c => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [L32.single_eq_emb12, L.h12, ← inner_conj_symm (L.P12 Y), L32.inner_P12 P hsa L,
        inner_conj_symm])
  have h := congrArg (fun F => F X) key
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  rw [← inner_conj_symm, h, inner_conj_symm]

lemma isSelfAdjoint_P13 (hsa : IsSelfAdjoint P) (L : ThreeCopyLift P) : IsSelfAdjoint L.P13 := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro X Y
  have key := L32.clm_ext_single ((innerSL ℂ Y).comp L.P13) (innerSL ℂ (L.P13 Y))
    (fun a c => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [L32.single_eq_emb13, L.h13, ← inner_conj_symm (L.P13 Y), L32.inner_P13 P hsa L,
        inner_conj_symm])
  have h := congrArg (fun F => F X) key
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  rw [← inner_conj_symm, h, inner_conj_symm]

lemma isSelfAdjoint_P23 (hsa : IsSelfAdjoint P) (L : ThreeCopyLift P) : IsSelfAdjoint L.P23 := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro X Y
  have key := L32.clm_ext_single ((innerSL ℂ Y).comp L.P23) (innerSL ℂ (L.P23 Y))
    (fun a c => by
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [L32.single_eq_emb23, L.h23, ← inner_conj_symm (L.P23 Y), L32.inner_P23 P hsa L,
        inner_conj_symm])
  have h := congrArg (fun F => F X) key
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
  rw [← inner_conj_symm, h, inner_conj_symm]

lemma isSelfAdjoint_Sop (hsa : IsSelfAdjoint P) (L : ThreeCopyLift P) : IsSelfAdjoint (Sop L) := by
  unfold Sop
  have h3 : IsSelfAdjoint (1 / 3 : ℂ) := by
    rw [isSelfAdjoint_iff]
    simp
  exact h3.smul (((isSelfAdjoint_P12 P hsa L).add (isSelfAdjoint_P13 P hsa L)).add
    (isSelfAdjoint_P23 P hsa L))

end L33

theorem solution {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (L : ThreeCopyLift P) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hspec : spectrum ℂ (Sop L) ⊆ gapSet α) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    16 * (pAcc P ψ - 3 / 2 * α) * (1 - pAcc P ψ) ≤ ‖gradField P ψ‖ ^ 2 := by
  have hsa : IsSelfAdjoint P := hP.1.isSelfAdjoint
  have hid : IsIdempotentElem P := hP.1.isIdempotentElem
  obtain ⟨m1, m2⟩ := lemma_3_2 P hP L ψ hψ
  set p := pAcc P ψ with hpdef
  set q := qVal P ψ with hqdef
  set x := tpow3 ψ with hx
  set S := Sop L with hS
  have hxn : ‖x‖ = 1 := by
    rw [hx]; unfold tpow3
    rw [norm_tensorVec, norm_tensorVec, hψ]; norm_num
  -- spectral inequality on `x`
  have hineq := L33.spec_ineq S (L33.isSelfAdjoint_Sop P hsa L) α hα1 hspec x
  have hSS : inner ℂ (S (S x)) x = (((p + 2 * q) / 3 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, ← ContinuousLinearMap.comp_apply, m2, Complex.conj_ofReal]
  have hS1 : inner ℂ (S x) x = ((p : ℝ) : ℂ) := by
    rw [← inner_conj_symm, m1, Complex.conj_ofReal]
  have hxx : inner ℂ x x = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hxn]; simp
  rw [hSS, hS1, hxx] at hineq
  simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.one_re] at hineq
  -- the gradient
  set Φ := P (tensorVec ψ ψ) with hΦ
  set w := ContinuousLinearMap.adjoint (ketRight ψ) Φ with hw
  have hPP : P Φ = Φ := by
    show P (P (tensorVec ψ ψ)) = P (tensorVec ψ ψ)
    rw [← ContinuousLinearMap.mul_apply, hid.eq]
  have hvPv : inner ℂ (tensorVec ψ ψ) Φ = inner ℂ Φ Φ := by
    calc inner ℂ (tensorVec ψ ψ) Φ = inner ℂ (tensorVec ψ ψ) (P Φ) := by rw [hPP]
      _ = inner ℂ (P (tensorVec ψ ψ)) Φ := L32.inner_selfAdj P hsa _ _
  have hΦΦ : inner ℂ Φ Φ = ((‖Φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hpre : p = ‖Φ‖ ^ 2 := by
    rw [hpdef]; unfold pAcc acc
    rw [← hΦ, hvPv, hΦΦ, Complex.ofReal_re]
  have hψw : inner ℂ ψ w = ((p : ℝ) : ℂ) := by
    rw [hw, ContinuousLinearMap.adjoint_inner_right, L32.ketRight_apply, hvPv, hΦΦ, hpre]
  have hwψ : RCLike.re (inner ℂ w ψ) = p := by
    rw [← inner_conj_symm, hψw, Complex.conj_ofReal]; simp
  have hww : ‖w‖ ^ 2 = q := by
    have h1 : inner ℂ ψ ((Kop P ψ ∘L Kop P ψ) ψ) = inner ℂ (Kop P ψ ψ) (Kop P ψ ψ) := by
      show inner ℂ ψ (ContinuousLinearMap.adjoint (ketRight ψ) (P (ketRight ψ (Kop P ψ ψ)))) = _
      rw [ContinuousLinearMap.adjoint_inner_right, L32.inner_selfAdj P hsa,
        ← ContinuousLinearMap.adjoint_inner_left]
      rfl
    have h2 : inner ℂ (Kop P ψ ψ) (Kop P ψ ψ) = ((‖Kop P ψ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hKw : Kop P ψ ψ = w := rfl
    rw [hqdef]; unfold qVal
    rw [h1, h2, Complex.ofReal_re, hKw]
  have hgrad : ‖gradField P ψ‖ ^ 2 = 16 * q - 16 * p ^ 2 := by
    have hg : gradField P ψ = (4 : ℂ) • w - ((4 * p : ℝ) : ℂ) • ψ := rfl
    have hww' : inner ℂ w w = ((q : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, ← hww]; push_cast; rfl
    have hwψ'' : inner ℂ w ψ = ((p : ℝ) : ℂ) := by
      rw [← inner_conj_symm, hψw, Complex.conj_ofReal]
    have hψψ : inner ℂ ψ ψ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hψ]; simp
    have key : ((‖gradField P ψ‖ ^ 2 : ℝ) : ℂ) = ((16 * q - 16 * p ^ 2 : ℝ) : ℂ) := by
      have h0 : ((‖gradField P ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (gradField P ψ) (gradField P ψ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h0, hg]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hww',
        hwψ'', hψw, hψψ, Complex.conj_ofReal, map_ofNat]
      push_cast
      ring
    exact_mod_cast key
  rw [hgrad]
  nlinarith [hineq]

