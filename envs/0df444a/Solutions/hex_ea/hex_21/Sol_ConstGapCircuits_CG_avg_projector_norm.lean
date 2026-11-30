-- Prove2me | solution 1 for ConstGapCircuits.CG.avg_projector_norm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:23:05.063148+00:00
-- url     : https://prove2.me/submissions/0d8156eb-d108-401d-8abb-a0bdfa3f6ed0

import Mathlib
import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder InnerProductSpace

namespace CGOPA
section CLM
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem gap_lemma (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ RCLike.re ⟪x, T x⟫_ℂ) (μ : ℝ)
    (hH : ∀ x, μ * RCLike.re ⟪x, T x⟫_ℂ ≤ RCLike.re ⟪x, T (T x)⟫_ℂ)
    (w : E) (hw : ∀ u, T u = 0 → ⟪u, w⟫_ℂ = 0) :
    μ * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, T w⟫_ℂ := by
  have hS : (T : E →ₗ[ℂ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT
  set n := Module.finrank ℂ E
  have hn : Module.finrank ℂ E = n := rfl
  set b := hS.eigenvectorBasis hn
  set lam := hS.eigenvalues hn
  have hTb : ∀ i, T (b i) = (lam i : ℂ) • b i := fun i => hS.apply_eigenvectorBasis hn i
  have hrepr : ∀ i, (b.repr (T w)).ofLp i = (lam i : ℂ) * (b.repr w).ofLp i :=
    fun i => hS.eigenvectorBasis_apply_self_apply hn w i
  have hinner : ⟪w, T w⟫_ℂ = ∑ i, (lam i : ℂ) * ((‖(b.repr w).ofLp i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrepr, RCLike.inner_apply]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm : ‖w‖ ^ 2 = ∑ i, ‖(b.repr w).ofLp i‖ ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
  have hlam : ∀ i, lam i = RCLike.re ⟪b i, T (b i)⟫_ℂ := by
    intro i
    rw [hTb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hlam2 : ∀ i, RCLike.re ⟪b i, T (T (b i))⟫_ℂ = lam i ^ 2 := by
    intro i
    rw [hTb, map_smul, hTb, smul_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp [sq]
  rw [hinner, hnorm, Finset.mul_sum]
  have : RCLike.re (∑ i, (lam i : ℂ) * ((‖(b.repr w).ofLp i‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i, lam i * ‖(b.repr w).ofLp i‖ ^ 2 := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul]; exact Complex.ofReal_re _
  rw [this]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hc : (b.repr w).ofLp i = 0
  · simp [hc]
  · have hl0 : 0 ≤ lam i := by rw [hlam]; exact hpos _
    have hne : lam i ≠ 0 := by
      intro h0
      apply hc
      rw [b.repr_apply_apply]
      apply hw
      rw [hTb, h0]; simp
    have hpos' : 0 < lam i := lt_of_le_of_ne hl0 (Ne.symm hne)
    have h1 := hH (b i)
    rw [hlam2, ← hlam] at h1
    have : μ ≤ lam i := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

theorem proj_re_inner (p : E →L[ℂ] E) (hpp : p * p = p) (hp : IsSelfAdjoint p) (x : E) :
    RCLike.re ⟪x, p x⟫_ℂ = ‖p x‖ ^ 2 := by
  have hadj : ∀ y z, ⟪p y, z⟫_ℂ = ⟪y, p z⟫_ℂ := fun y z => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hp.star_eq]
  have : ⟪x, p x⟫_ℂ = ⟪p x, p x⟫_ℂ := by
    rw [hadj, ← ContinuousLinearMap.mul_apply, hpp]
  rw [this, inner_self_eq_norm_sq_to_K]; norm_cast

theorem proj_norm_sub (p : E →L[ℂ] E) (hpp : p * p = p) (hp : IsSelfAdjoint p) (x : E) :
    ‖x - p x‖ ^ 2 = ‖x‖ ^ 2 - ‖p x‖ ^ 2 := by
  have hadj : ∀ y z, ⟪p y, z⟫_ℂ = ⟪y, p z⟫_ℂ := fun y z => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hp.star_eq]
  have horth : ⟪p x, x - p x⟫_ℂ = 0 := by
    rw [inner_sub_right, hadj x x, hadj x (p x), ← ContinuousLinearMap.mul_apply p p, hpp, sub_self]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (p x) (x - p x) horth
  rw [add_sub_cancel] at this
  linarith

theorem rayleigh_decomp (A P : E →L[ℂ] E) (hAP : A * P = P) (hPA : P * A = P) (hPP : P * P = P)
    (hP : ContinuousLinearMap.adjoint P = P) (v : E) :
    RCLike.re ⟪v, (A - P) v⟫_ℂ = RCLike.re ⟪v - P v, A (v - P v)⟫_ℂ ∧ ‖v - P v‖ ≤ ‖v‖ := by
  have hAPv : ∀ w, A (P w) = P w := fun w => by
    rw [← ContinuousLinearMap.mul_apply, hAP]
  have hPAv : ∀ w, P (A w) = P w := fun w => by
    rw [← ContinuousLinearMap.mul_apply, hPA]
  have hPPv : ∀ w, P (P w) = P w := fun w => by
    rw [← ContinuousLinearMap.mul_apply, hPP]
  have hadj : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP]
  constructor
  · congr 1
    rw [map_sub, hAPv, inner_sub_left, inner_sub_right, inner_sub_right, hadj, hadj, hPAv, hPPv,
      ContinuousLinearMap.sub_apply, inner_sub_right]
    ring
  · have horth : ⟪P v, v - P v⟫_ℂ = 0 := by
      rw [inner_sub_right, hadj v v, hadj v (P v), hPPv, sub_self]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) (v - P v) horth
    rw [add_sub_cancel] at this
    have h2 : ‖v - P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      nlinarith [mul_self_nonneg ‖P v‖, sq_nonneg ‖v - P v‖, sq_nonneg ‖v‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem norm_le_of_rayleigh (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v, |RCLike.re ⟪v, T v⟫_ℂ| ≤ c * ‖v‖ ^ 2) : ‖T‖ ≤ c := by
  have hS : (T : E →ₗ[ℂ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hS]
  refine ciSup_le fun x => ?_
  by_cases hx : x = 0
  · simp [hx, hc]
  · have hpos : 0 < ‖x‖ ^ 2 := by positivity
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf, abs_div,
      abs_of_pos hpos, div_le_iff₀ hpos]
    have := h x
    rwa [← inner_conj_symm, RCLike.conj_re] at this

end CLM
end CGOPA

open scoped ComplexOrder InnerProductSpace
open ConstGapCircuits
open scoped Matrix

namespace CGOPA

theorem psd_re {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef)
    (x : EuclideanSpace ℂ (Fin d)) :
    0 ≤ RCLike.re ⟪x, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A x⟫_ℂ := by
  have h := hA.dotProduct_mulVec_nonneg x.ofLp
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  exact (Complex.le_def.1 h).1

theorem sa_of_herm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A) := by
  show star _ = _
  rw [← map_star, Matrix.star_eq_conjTranspose, hA.eq]

theorem mat_eq_of_mulVec {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simp [h])

theorem avg_projector_norm_core {ι : Type} [Fintype ι] {d : ℕ}
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, P i * P i = P i ∧ (P i).IsHermitian) (hQ : Q * Q = Q ∧ Q.IsHermitian)
    (hfix : ∀ v : Fin d → ℂ, Matrix.mulVec Q v = v ↔ ∀ i, Matrix.mulVec (P i) v = v)
    (μ : ℝ) (hμ : 0 ≤ μ) (hμL : μ ≤ Fintype.card ι)
    (hH : ((∑ i, (1 - P i)) ^ 2 - (μ : ℂ) • ∑ i, (1 - P i)).PosSemidef) :
    opNorm ((Fintype.card ι : ℂ)⁻¹ • ∑ i, P i - Q) ≤ 1 - μ / Fintype.card ι := by
  classical
  have hPQ : ∀ i, P i * Q = Q := by
    intro i
    apply mat_eq_of_mulVec; intro v
    rw [← Matrix.mulVec_mulVec]
    exact ((hfix (Q *ᵥ v)).1 (by rw [Matrix.mulVec_mulVec, hQ.1])) i
  have hQP : ∀ i, Q * P i = Q := by
    intro i
    have := congrArg Matrix.conjTranspose (hPQ i)
    rwa [Matrix.conjTranspose_mul, hQ.2.eq, (hP i).2.eq] at this
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hL | hL
  · have hE : IsEmpty ι := Fintype.card_eq_zero_iff.1 hL
    have hQ1 : Q = 1 := mat_eq_of_mulVec _ _ fun v => by
      rw [Matrix.one_mulVec]; exact (hfix v).2 fun i => hE.elim i
    have hsum : ∑ i, P i = 0 := by simp
    rw [hsum, hQ1, hL]
    simp only [opNorm, smul_zero, zero_sub, map_neg, map_one, norm_neg, Nat.cast_zero, div_zero,
      sub_zero]
    exact ContinuousLinearMap.norm_id_le
  set L := Fintype.card ι with hLdef
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set H := ∑ i, (1 - P i) with hHdef
  have hsumP : ∑ i, P i = (L : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H := by
    rw [hHdef, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ]
    abel
  set M := (L : ℂ)⁻¹ • ∑ i, P i with hMdef
  have hMeq : M = 1 - (L : ℂ)⁻¹ • H := by
    rw [hMdef, hsumP, smul_sub, smul_smul, inv_mul_cancel₀ hLc, one_smul]
  have hMQ : M * Q = Q := by
    rw [hMdef, Matrix.smul_mul, Finset.sum_mul]
    simp_rw [hPQ]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hLc, one_smul]
  have hQM : Q * M = Q := by
    rw [hMdef, Matrix.mul_smul, Finset.mul_sum]
    simp_rw [hQP]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hLc, one_smul]
  have hHherm : H.IsHermitian := by
    rw [hHdef]
    exact isSelfAdjoint_sum _ fun i _ => (Matrix.isHermitian_one.sub (hP i).2)
  have hMherm : (M - Q).IsHermitian := by
    rw [hMeq]
    refine (Matrix.isHermitian_one.sub ?_).sub hQ.2
    show ((L : ℂ)⁻¹ • H)ᴴ = _
    rw [Matrix.conjTranspose_smul, hHherm.eq]
    simp
  set p : ι → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    fun i => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (P i) with hpdef
  set q := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) Q with hqdef
  set h := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) H with hhdef
  have hpp : ∀ i, p i * p i = p i := fun i => by
    simp only [hpdef]; rw [← map_mul, (hP i).1]
  have hpsa : ∀ i, IsSelfAdjoint (p i) := fun i => sa_of_herm _ (hP i).2
  have hqsa : IsSelfAdjoint q := sa_of_herm _ hQ.2
  have hhsa : IsSelfAdjoint h := sa_of_herm _ hHherm
  have hhx : ∀ x, h x = ∑ i, (x - p i x) := by
    intro x
    rw [hhdef, hHdef, map_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, map_one]; rfl
  have hterm : ∀ x i, RCLike.re ⟪x, x - p i x⟫_ℂ = ‖x - p i x‖ ^ 2 := by
    intro x i
    rw [inner_sub_right, map_sub, inner_self_eq_norm_sq_to_K, proj_re_inner _ (hpp i) (hpsa i),
      proj_norm_sub _ (hpp i) (hpsa i)]
    norm_cast
  have hre : ∀ x, RCLike.re ⟪x, h x⟫_ℂ = ∑ i, ‖x - p i x‖ ^ 2 := by
    intro x
    rw [hhx, inner_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hterm x i
  have hpos : ∀ x, 0 ≤ RCLike.re ⟪x, h x⟫_ℂ := fun x => by
    rw [hre]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hupper : ∀ x, RCLike.re ⟪x, h x⟫_ℂ ≤ L * ‖x‖ ^ 2 := by
    intro x
    rw [hre]
    have : ∀ i ∈ Finset.univ, ‖x - p i x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun i _ => by
      rw [proj_norm_sub _ (hpp i) (hpsa i)]; nlinarith [sq_nonneg ‖p i x‖]
    calc ∑ i, ‖x - p i x‖ ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum this
      _ = L * ‖x‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hHH : ∀ x, μ * RCLike.re ⟪x, h x⟫_ℂ ≤ RCLike.re ⟪x, h (h x)⟫_ℂ := by
    intro x
    have h0 := psd_re _ hH x
    rw [map_sub, map_smul, pow_two, map_mul, ← hhdef, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, inner_sub_right,
      inner_smul_right, map_sub] at h0
    have : RCLike.re ((μ : ℂ) * ⟪x, h x⟫_ℂ) = μ * RCLike.re ⟪x, h x⟫_ℂ := by
      simp [Complex.re_ofReal_mul]
    rw [this] at h0
    linarith
  have hker : ∀ u, h u = 0 → q u = u := by
    intro u hu
    have h0 : ∑ i, ‖u - p i u‖ ^ 2 = 0 := by rw [← hre, hu, inner_zero_right, map_zero]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖u - p i u‖).1 h0
    have h2 : ∀ i, P i *ᵥ u.ofLp = u.ofLp := by
      intro i
      have := h1 i (Finset.mem_univ i)
      have hpu : p i u = u := by
        have : ‖u - p i u‖ = 0 := by simpa using this
        exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
      have := congrArg WithLp.ofLp hpu
      simpa [hpdef] using this
    have h3 := (hfix u.ofLp).2 h2
    apply WithLp.ofLp_injective
    simpa [hqdef] using h3
  have hqadj : ContinuousLinearMap.adjoint q = q := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hqsa.star_eq
  have hmq : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M * q = q := by
    rw [hqdef, ← map_mul, hMQ]
  have hqm : q * Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M = q := by
    rw [hqdef, ← map_mul, hQM]
  have hqq : q * q = q := by rw [hqdef, ← map_mul, hQ.1]
  have hc : 0 ≤ 1 - μ / L := by
    rw [sub_nonneg, div_le_one hLr]; exact hμL
  unfold opNorm
  refine norm_le_of_rayleigh _ (sa_of_herm _ hMherm) _ hc fun v => ?_
  obtain ⟨hd1, hd2⟩ := rayleigh_decomp _ q hmq hqm hqq hqadj v
  rw [map_sub, hd1]
  set w := v - q v with hwdef
  have hw : ∀ u, h u = 0 → ⟪u, w⟫_ℂ = 0 := by
    intro u hu
    rw [hwdef, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hqadj, hker u hu,
      sub_self]
  have hgap := gap_lemma h hhsa hpos μ hHH w hw
  have hup := hupper w
  have hMw : RCLike.re ⟪w, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M w⟫_ℂ =
      ‖w‖ ^ 2 - (L : ℝ)⁻¹ * RCLike.re ⟪w, h w⟫_ℂ := by
    have hTM : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M = 1 - (L : ℂ)⁻¹ • h := by
      rw [hMeq, map_sub, map_one, map_smul]
    rw [hTM, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, inner_sub_right,
      inner_smul_right, map_sub, inner_self_eq_norm_sq_to_K]
    have : ((L : ℂ))⁻¹ = (((L : ℝ))⁻¹ : ℝ) := by push_cast; rfl
    rw [this]
    simp [Complex.re_ofReal_mul]
    norm_cast
  rw [hMw]
  have hN : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd2 2
  set X := RCLike.re ⟪w, h w⟫_ℂ
  set N := ‖w‖ ^ 2
  have ht : (L : ℝ)⁻¹ * L = 1 := inv_mul_cancel₀ hLr.ne'
  have htpos : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hLr.le
  rw [abs_le]
  have hdiv : μ / L = μ * (L : ℝ)⁻¹ := div_eq_mul_inv _ _
  rw [hdiv] at hc ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hup htpos, mul_nonneg hc (sq_nonneg ‖v‖)]
  · nlinarith [mul_le_mul_of_nonneg_left hgap htpos, mul_le_mul_of_nonneg_left hN hc]

end CGOPA

theorem solution {ι : Type} [Fintype ι] {d : ℕ}
    (P : ι → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
    (hP : ∀ i, P i * P i = P i ∧ (P i).IsHermitian) (hQ : Q * Q = Q ∧ Q.IsHermitian)
    (hfix : ∀ v : Fin d → ℂ, Matrix.mulVec Q v = v ↔ ∀ i, Matrix.mulVec (P i) v = v)
    (μ : ℝ) (hμ : 0 ≤ μ) (hμL : μ ≤ Fintype.card ι)
    (hH : ((∑ i, (1 - P i)) ^ 2 - (μ : ℂ) • ∑ i, (1 - P i)).PosSemidef) :
    opNorm ((Fintype.card ι : ℂ)⁻¹ • ∑ i, P i - Q) ≤ 1 - μ / Fintype.card ι :=
  CGOPA.avg_projector_norm_core P Q hP hQ hfix μ hμ hμL hH
