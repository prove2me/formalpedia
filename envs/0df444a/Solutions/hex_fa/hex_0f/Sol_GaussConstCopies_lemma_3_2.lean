-- Prove2me | solution 1 for GaussConstCopies.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:59:44.294238+00:00
-- url     : https://prove2.me/submissions/39361eba-bea6-4890-aadc-7d52e9d6df3a

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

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

theorem solution {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (L : ThreeCopyLift P) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    inner ℂ (tpow3 ψ) (Sop L (tpow3 ψ)) = ((pAcc P ψ : ℝ) : ℂ) ∧
      inner ℂ (tpow3 ψ) ((Sop L ∘L Sop L) (tpow3 ψ)) =
        (((pAcc P ψ + 2 * qVal P ψ) / 3 : ℝ) : ℂ) := by
  classical
  have hsa : IsSelfAdjoint P := hP.1.isSelfAdjoint
  have hid : IsIdempotentElem P := hP.1.isIdempotentElem
  have hψψ : inner ℂ ψ ψ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  set Φ := P (tensorVec ψ ψ) with hΦ
  have hPP : P Φ = Φ := by
    show P (P (tensorVec ψ ψ)) = P (tensorVec ψ ψ)
    rw [← ContinuousLinearMap.mul_apply, hid.eq]
  -- the value `p`
  have hvPv : inner ℂ (tensorVec ψ ψ) Φ = inner ℂ Φ Φ := by
    calc inner ℂ (tensorVec ψ ψ) Φ = inner ℂ (tensorVec ψ ψ) (P Φ) := by rw [hPP]
      _ = inner ℂ (P (tensorVec ψ ψ)) Φ := L32.inner_selfAdj P hsa _ _
  have hΦΦ : inner ℂ Φ Φ = ((‖Φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hpre : pAcc P ψ = ‖Φ‖ ^ 2 := by
    unfold pAcc acc
    rw [← hΦ, hvPv, hΦΦ, Complex.ofReal_re]
  have hp : inner ℂ (tensorVec ψ ψ) Φ = ((pAcc P ψ : ℝ) : ℂ) := by rw [hvPv, hΦΦ, hpre]
  have hpΦ : inner ℂ Φ Φ = ((pAcc P ψ : ℝ) : ℂ) := by rw [hΦΦ, hpre]
  -- symmetry of `Φ`
  have hsw : swapVec (tensorVec ψ ψ) = tensorVec ψ ψ := by
    ext x
    show ψ x.2 * ψ x.1 = ψ x.1 * ψ x.2
    ring
  have hΦsw : swapVec Φ = Φ := by rw [hΦ, ← hP.2, hsw]
  have hsym : ∀ i j, Φ (j, i) = Φ (i, j) := by
    intro i j
    have := congrArg (fun f : Ell2 (ι × ι) => f (i, j)) hΦsw
    exact this
  -- the value `q`
  set Q : ℂ := ∑' a, conj (L32.wv Φ ψ a) * L32.wv Φ ψ a with hQ
  have hK : ∀ a, (Kop P ψ ψ) a = L32.wv Φ ψ a := by
    intro a
    show (ContinuousLinearMap.adjoint (ketRight ψ) (P (ketRight ψ ψ))) a = _
    rw [L32.ketRight_apply]
    exact L32.adjoint_ketRight_apply ψ Φ a
  have hq : ((qVal P ψ : ℝ) : ℂ) = Q := by
    have h1 : inner ℂ ψ ((Kop P ψ ∘L Kop P ψ) ψ) = inner ℂ (Kop P ψ ψ) (Kop P ψ ψ) := by
      show inner ℂ ψ (ContinuousLinearMap.adjoint (ketRight ψ) (P (ketRight ψ (Kop P ψ ψ)))) = _
      rw [ContinuousLinearMap.adjoint_inner_right, L32.inner_selfAdj P hsa,
        ← ContinuousLinearMap.adjoint_inner_left]
      rfl
    have h2 : inner ℂ (Kop P ψ ψ) (Kop P ψ ψ) = ((‖Kop P ψ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h3 : qVal P ψ = ‖Kop P ψ ψ‖ ^ 2 := by
      unfold qVal
      rw [h1, h2, Complex.ofReal_re]
    rw [h3, ← h2, L32.inner_eq]
    exact tsum_congr fun a => by rw [hK a]
  have hQreal : conj Q = Q := by
    rw [hQ, Complex.conj_tsum]
    refine tsum_congr fun a => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  -- the cross terms
  have c1213 : inner ℂ (emb12 Φ ψ) (emb13 Φ ψ) = Q := by
    rw [L32.inner_eq]
    have hs := L32.summable_inner' (emb12 Φ ψ) (emb13 Φ ψ)
    have heq : (fun x => conj (emb12 Φ ψ x) * emb13 Φ ψ x) = fun x : ι × ι × ι =>
        (conj (Φ (x.1, x.2.1)) * ψ x.2.1) * (conj (ψ x.2.2) * Φ (x.1, x.2.2)) := by
      funext x
      rw [L32.emb12_apply, L32.emb13_apply, map_mul]
      ring
    rw [heq] at hs ⊢
    exact L32.tsum_triple Φ Φ ψ hs
  let σ : ι × ι × ι ≃ ι × ι × ι :=
    { toFun := fun x => (x.2.1, (x.1, x.2.2))
      invFun := fun y => (y.2.1, (y.1, y.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let τ : ι × ι × ι ≃ ι × ι × ι :=
    { toFun := fun x => (x.2.2, (x.1, x.2.1))
      invFun := fun y => (y.2.1, (y.2.2, y.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  set f : ι × ι × ι → ℂ := fun x =>
    (conj (Φ (x.1, x.2.1)) * ψ x.2.1) * (conj (ψ x.2.2) * Φ (x.1, x.2.2)) with hf
  have c1223 : inner ℂ (emb12 Φ ψ) (emb23 Φ ψ) = Q := by
    rw [L32.inner_eq]
    have hs := L32.summable_inner' (emb12 Φ ψ) (emb23 Φ ψ)
    have heq : (fun x => conj (emb12 Φ ψ x) * emb23 Φ ψ x) = f ∘ σ := by
      funext x
      simp only [Function.comp_apply, hf, σ, Equiv.coe_fn_mk]
      rw [L32.emb12_apply, L32.emb23_apply, map_mul, hsym x.1 x.2.1]
      ring
    rw [heq] at hs ⊢
    rw [Function.comp_def, σ.tsum_eq f]
    exact L32.tsum_triple Φ Φ ψ ((σ.summable_iff).mp hs)
  have c1323 : inner ℂ (emb13 Φ ψ) (emb23 Φ ψ) = Q := by
    rw [L32.inner_eq]
    have hs := L32.summable_inner' (emb13 Φ ψ) (emb23 Φ ψ)
    have heq : (fun x => conj (emb13 Φ ψ x) * emb23 Φ ψ x) = f ∘ τ := by
      funext x
      simp only [Function.comp_apply, hf, τ, Equiv.coe_fn_mk]
      rw [L32.emb13_apply, L32.emb23_apply, map_mul, hsym x.1 x.2.2, hsym x.2.1 x.2.2]
      ring
    rw [heq] at hs ⊢
    rw [Function.comp_def, τ.tsum_eq f]
    exact L32.tsum_triple Φ Φ ψ ((τ.summable_iff).mp hs)
  have c1312 : inner ℂ (emb13 Φ ψ) (emb12 Φ ψ) = Q := by
    rw [← inner_conj_symm, c1213, hQreal]
  have c2312 : inner ℂ (emb23 Φ ψ) (emb12 Φ ψ) = Q := by
    rw [← inner_conj_symm, c1223, hQreal]
  have c2313 : inner ℂ (emb23 Φ ψ) (emb13 Φ ψ) = Q := by
    rw [← inner_conj_symm, c1323, hQreal]
  have d12 : inner ℂ (emb12 Φ ψ) (emb12 Φ ψ) = ((pAcc P ψ : ℝ) : ℂ) := by
    rw [L32.inner_emb12, hψψ, hpΦ, mul_one]
  have d13 : inner ℂ (emb13 Φ ψ) (emb13 Φ ψ) = ((pAcc P ψ : ℝ) : ℂ) := by
    rw [L32.inner_emb13, hψψ, hpΦ, mul_one]
  have d23 : inner ℂ (emb23 Φ ψ) (emb23 Φ ψ) = ((pAcc P ψ : ℝ) : ℂ) := by
    rw [L32.inner_emb23, hψψ, hpΦ, mul_one]
  -- the lifted operators on `ψ^{⊗3}`
  have hT12 : ∀ Y, inner ℂ (tpow3 ψ) (L.P12 Y) = inner ℂ (emb12 Φ ψ) Y := by
    intro Y; rw [L32.tpow3_eq_emb12 ψ]; exact L32.inner_P12 P hsa L _ _ Y
  have hT13 : ∀ Y, inner ℂ (tpow3 ψ) (L.P13 Y) = inner ℂ (emb13 Φ ψ) Y := by
    intro Y; rw [L32.tpow3_eq_emb13 ψ]; exact L32.inner_P13 P hsa L _ _ Y
  have hT23 : ∀ Y, inner ℂ (tpow3 ψ) (L.P23 Y) = inner ℂ (emb23 Φ ψ) Y := by
    intro Y; rw [L32.tpow3_eq_emb23 ψ]; exact L32.inner_P23 P hsa L _ _ Y
  have e12 : L.P12 (tpow3 ψ) = emb12 Φ ψ := by rw [L32.tpow3_eq_emb12, L.h12]
  have e13 : L.P13 (tpow3 ψ) = emb13 Φ ψ := by rw [L32.tpow3_eq_emb13, L.h13]
  have e23 : L.P23 (tpow3 ψ) = emb23 Φ ψ := by rw [L32.tpow3_eq_emb23, L.h23]
  have f12 : inner ℂ (tpow3 ψ) (L.P12 (tpow3 ψ)) = ((pAcc P ψ : ℝ) : ℂ) := by
    rw [e12, L32.tpow3_eq_emb12 ψ, L32.inner_emb12, hψψ, mul_one, hp]
  have f13 : inner ℂ (tpow3 ψ) (L.P13 (tpow3 ψ)) = ((pAcc P ψ : ℝ) : ℂ) := by
    rw [e13, L32.tpow3_eq_emb13 ψ, L32.inner_emb13, hψψ, mul_one, hp]
  have f23 : inner ℂ (tpow3 ψ) (L.P23 (tpow3 ψ)) = ((pAcc P ψ : ℝ) : ℂ) := by
    rw [e23, L32.tpow3_eq_emb23 ψ, L32.inner_emb23, hψψ, mul_one, hp]
  constructor
  · unfold Sop
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, inner_smul_right,
      inner_add_right, f12, f13, f23]
    ring
  · show inner ℂ (tpow3 ψ) (Sop L (Sop L (tpow3 ψ))) = _
    unfold Sop
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, map_add, map_smul,
      inner_smul_right, inner_add_right, hT12, hT13, hT23, e12, e13, e23]
    rw [d12, d13, d23, c1213, c1223, c1323, c1312, c2312, c2313, ← hq]
    push_cast
    ring
