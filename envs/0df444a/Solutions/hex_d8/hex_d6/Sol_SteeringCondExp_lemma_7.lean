-- Prove2me | solution 1 for SteeringCondExp.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:12:44.548929+00:00
-- url     : https://prove2.me/submissions/24bc49b0-3cac-496e-a095-f64fa96a754b

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

open scoped InnerProductSpace ComplexOrder

open SteeringCondExp

namespace L7Aux

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `⟪a u, b v⟫ = ⟪u, (a⋆ b) v⟫`. -/
theorem inner_map_map (a b : H →L[ℂ] H) (u v : H) :
    ⟪a u, b v⟫_ℂ = ⟪u, (star a * b) v⟫_ℂ := by
  rw [show (star a * b) v = star a (b v) from rfl, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

omit [CompleteSpace H] in
theorem re_inner_self' (y : H) : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simpa using this

theorem re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (y : E) :
    (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) y
  simpa using this

theorem memℓp_two_of_summable {E : Type*} [NormedAddCommGroup E] {α : Type*} (f : α → E)
    (hf : Summable fun i => ‖f i‖ ^ 2) : Memℓp f 2 := by
  apply memℓp_gen
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hf

end L7Aux

open L7Aux in
/-- Lemma 7 (arXiv:2608.10783v1, p. 14): for a state vector `Ω ∈ H` and a von Neumann algebra
`A ⊂ B(H)`, the commutant `A′` can steer `A` relative to `Ω`. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (A : VonNeumannAlgebra H) (Ω : H) (hΩ : ‖Ω‖ = 1) :
    CanSteer (A.commutant : Set (H →L[ℂ] H)) (A : Set (H →L[ℂ] H)) 1 (vecState Ω) := by
  intro ι _ ωx hens
  obtain ⟨hnorm, hsum⟩ := hens
  choose ξ _hξs hξ using hnorm
  -- basic facts
  have hstar : ∀ a ∈ A, star a ∈ A := fun a ha => star_mem ha
  have hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A := fun a ha b hb => mul_mem ha hb
  have hone : (1 : H →L[ℂ] H) ∈ A := one_mem _
  -- per-term formula: `Σ_n ⟪a ξ, b ξ⟫ = ωx x (a⋆ b)`
  have hpair : ∀ a ∈ A, ∀ b ∈ A, ∀ x,
      HasSum (fun n => ⟪a (ξ x n), b (ξ x n)⟫_ℂ) (ωx x (star a * b)) := by
    intro a ha b hb x
    have := hξ x (star a * b) (hmul _ (hstar a ha) b hb)
    simpa only [inner_map_map] using this
  have hpairsum : ∀ a ∈ A, ∀ b ∈ A,
      HasSum (fun x => ωx x (star a * b)) ⟪a Ω, b Ω⟫_ℂ := by
    intro a ha b hb
    have := hsum (star a * b) (hmul _ (hstar a ha) b hb)
    simpa only [vecState, inner_map_map] using this
  -- squared norms
  have hsq : ∀ a ∈ A, ∀ x, HasSum (fun n => ‖a (ξ x n)‖ ^ 2) (ωx x (star a * a)).re := by
    intro a ha x
    have h := ((Complex.hasSum_iff _ _).mp (hpair a ha a ha x)).1
    simpa only [re_inner_self] using h
  have hsqsum : ∀ a ∈ A, HasSum (fun x => (ωx x (star a * a)).re) (‖a Ω‖ ^ 2) := by
    intro a ha
    have h := ((Complex.hasSum_iff _ _).mp (hpairsum a ha a ha)).1
    simpa only [re_inner_self] using h
  -- the inner ℓ²-vectors and the big vector
  have hmem1 : ∀ a ∈ A, ∀ x, Memℓp (fun n => a (ξ x n)) 2 := fun a ha x =>
    memℓp_two_of_summable _ (hsq a ha x).summable
  have hin1 : ∀ a (ha : a ∈ A) b (hb : b ∈ A) x,
      ⟪(⟨fun n => a (ξ x n), hmem1 a ha x⟩ : lp (fun _ : ℕ => H) 2),
        (⟨fun n => b (ξ x n), hmem1 b hb x⟩ : lp (fun _ : ℕ => H) 2)⟫_ℂ = ωx x (star a * b) :=
    fun a ha b hb x => (lp.hasSum_inner _ _).unique (hpair a ha b hb x)
  have hmem2 : ∀ a (ha : a ∈ A), Memℓp (fun x =>
      (⟨fun n => a (ξ x n), hmem1 a ha x⟩ : lp (fun _ : ℕ => H) 2)) 2 := by
    intro a ha
    apply memℓp_two_of_summable
    refine (hsqsum a ha).summable.congr (fun x => ?_)
    rw [← re_inner_self, hin1 a ha a ha x]
  obtain ⟨W, hW⟩ : ∃ W : ↥A.toStarSubalgebra →ₗ[ℂ] lp (fun _ : ι => lp (fun _ : ℕ => H) 2) 2,
      ∀ a x n, ((W a : ∀ x, lp (fun _ : ℕ => H) 2) x : ℕ → H) n = (a : H →L[ℂ] H) (ξ x n) := by
    refine ⟨{ toFun := fun a => ⟨fun x => ⟨fun n => (a : H →L[ℂ] H) (ξ x n), hmem1 a a.2 x⟩,
                hmem2 a a.2⟩
              map_add' := ?_, map_smul' := ?_ }, fun a x n => rfl⟩
    · intro a b
      refine lp.ext (funext fun x => lp.ext (funext fun n => ?_))
      simp only [Pi.add_apply, lp.coeFn_add]
      simp
    · intro c a
      refine lp.ext (funext fun x => lp.ext (funext fun n => ?_))
      simp
  have hWx : ∀ (a b : ↥A.toStarSubalgebra) x,
      ⟪(W a) x, (W b) x⟫_ℂ = ωx x (star (a : H →L[ℂ] H) * b) := by
    intro a b x
    have h := lp.hasSum_inner (𝕜 := ℂ) ((W a) x) ((W b) x)
    simp only [hW] at h
    exact h.unique (hpair _ a.2 _ b.2 x)
  have hW2 : ∀ a b : ↥A.toStarSubalgebra,
      ⟪W a, W b⟫_ℂ = ⟪(a : H →L[ℂ] H) Ω, (b : H →L[ℂ] H) Ω⟫_ℂ := by
    intro a b
    have h := lp.hasSum_inner (𝕜 := ℂ) (W a) (W b)
    simp only [hWx] at h
    exact h.unique (hpairsum _ a.2 _ b.2)
  -- the cyclic subspace `K = [AΩ]`
  set K : Submodule ℂ H := cyclicSubspace (A : Set (H →L[ℂ] H)) Ω with hK
  have hKdef : K = (Submodule.span ℂ ((fun a : H →L[ℂ] H => a Ω) '' (A : Set (H →L[ℂ] H)))).topologicalClosure := rfl
  have hAK : ∀ a ∈ A, a Ω ∈ K := fun a ha => by
    rw [hKdef]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  have hKclosed : IsClosed (K : Set H) := by
    rw [hKdef]; exact Submodule.isClosed_topologicalClosure _
  have hKinv : ∀ c ∈ A, ∀ k ∈ K, c k ∈ K := by
    intro c hc
    have : K ≤ K.comap (c : H →ₗ[ℂ] H) := by
      conv_lhs => rw [hKdef]
      apply Submodule.topologicalClosure_minimal
      · rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact hAK (c * a) (hmul c hc a ha)
      · exact hKclosed.preimage c.continuous
    exact fun k hk => this hk
  have hKperp : ∀ c ∈ A, ∀ w ∈ Kᗮ, c w ∈ Kᗮ := by
    intro c hc w hw
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.inner_right_of_mem_orthogonal (hKinv _ (hstar c hc) k hk) hw
  -- the dense subspace `AΩ + K^⊥` and the map `e`
  obtain ⟨e, he⟩ : ∃ e : (↥A.toStarSubalgebra × ↥Kᗮ) →ₗ[ℂ] H,
      ∀ z, e z = (z.1 : H →L[ℂ] H) Ω + (z.2 : H) := by
    refine ⟨{ toFun := fun z => (z.1 : H →L[ℂ] H) Ω + (z.2 : H)
              map_add' := ?_, map_smul' := ?_ }, fun z => rfl⟩
    · intro z z'
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
      rw [show ((z.1 + z'.1 : ↥A.toStarSubalgebra) : H →L[ℂ] H) = (z.1 : H →L[ℂ] H) + z'.1 from rfl,
        ContinuousLinearMap.add_apply]
      abel
    · intro c z
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]
      rw [show ((c • z.1 : ↥A.toStarSubalgebra) : H →L[ℂ] H) = c • (z.1 : H →L[ℂ] H) from rfl,
        ContinuousLinearMap.smul_apply, smul_add]
  have hdense : DenseRange e := by
    have hcl : (LinearMap.range e).topologicalClosure = ⊤ := by
      rw [eq_top_iff, ← Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := K)]
      apply sup_le
      · conv_lhs => rw [hKdef]
        apply Submodule.topologicalClosure_mono
        rw [Submodule.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨(⟨a, ha⟩, 0), by simp [he]⟩
      · intro w hw
        apply Submodule.le_topologicalClosure
        exact ⟨(0, ⟨w, hw⟩), by simp [he]⟩
    have := Submodule.dense_iff_topologicalClosure_eq_top.mpr hcl
    rwa [LinearMap.coe_range] at this
  have hbound : ∀ z, ‖W z.1‖ ≤ 1 * ‖e z‖ := by
    rintro ⟨a, w⟩
    rw [he, one_mul]
    have h1 : ‖W a‖ ^ 2 = ‖(a : H →L[ℂ] H) Ω‖ ^ 2 := by
      rw [← re_inner_self, hW2, re_inner_self]
    have horth : ⟪(a : H →L[ℂ] H) Ω, (w : H)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hAK _ a.2) w.2
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have h3 := norm_nonneg (W a)
    have h4 := norm_nonneg ((a : H →L[ℂ] H) Ω + (w : H))
    have h5 := norm_nonneg (w : H)
    nlinarith
  obtain ⟨V, hV⟩ : ∃ V : H →L[ℂ] lp (fun _ : ι => lp (fun _ : ℕ => H) 2) 2,
      ∀ z, V (e z) = W z.1 :=
    ⟨LinearMap.extendOfNorm (W ∘ₗ LinearMap.fst ℂ _ _) e,
      fun z => LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ z⟩
  have hVe : ∀ (a : ↥A.toStarSubalgebra) (w : ↥Kᗮ), V ((a : H →L[ℂ] H) Ω + (w : H)) = W a := by
    intro a w
    have := hV (a, w)
    rwa [he] at this
  have hVa : ∀ (a : H →L[ℂ] H) (ha : a ∈ A), V (a Ω) = W ⟨a, ha⟩ := by
    intro a ha
    have := hVe ⟨a, ha⟩ 0
    simpa using this
  -- `V⋆V = p`
  have hVV : ∀ u v : H, ⟪V u, V v⟫_ℂ = ⟪u, K.starProjection v⟫_ℂ := by
    intro u v
    refine hdense.induction_on₂ (p := fun u v => ⟪V u, V v⟫_ℂ = ⟪u, K.starProjection v⟫_ℂ) ?_ ?_ u v
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rintro ⟨a, w⟩ ⟨b, w'⟩
      rw [hV (a, w), hV (b, w'), he, he]
      dsimp only
      rw [hW2, map_add, Submodule.starProjection_eq_self_iff.mpr (hAK _ b.2),
        (Submodule.starProjection_apply_eq_zero_iff (K := K)).mpr w'.2, add_zero, inner_add_left,
        Submodule.inner_left_of_mem_orthogonal (hAK _ b.2) w.2, add_zero]
  -- the operators `t_x`
  classical
  set S : ι → H →L[ℂ] lp (fun _ : ℕ => H) 2 :=
    fun x => (lp.evalCLM ℂ (fun _ : ι => lp (fun _ : ℕ => H) 2) 2 x).comp V with hSdef
  have hSapp : ∀ x u, S x u = (V u) x := fun x u => rfl
  set t : ι → H →L[ℂ] H := fun x => (ContinuousLinearMap.adjoint (S x)).comp (S x) with htdef
  have ht_inner : ∀ x u v, ⟪u, t x v⟫_ℂ = ⟪(V u) x, (V v) x⟫_ℂ := by
    intro x u v
    simp only [htdef, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      hSapp]
  have ht_pos : ∀ x, (t x).IsPositive := fun x =>
    ContinuousLinearMap.isPositive_adjoint_comp_self (S x)
  have hSadj : ∀ x z, ContinuousLinearMap.adjoint (S x) z = ContinuousLinearMap.adjoint V
      (lp.single 2 x z) := by
    intro x z
    refine ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      lp.inner_single_right, hSapp]
  have hsum_t : ∀ v, HasSum (fun x => t x v) (K.starProjection v) := by
    intro v
    have h1 := lp.hasSum_single (E := fun _ : ι => lp (fun _ : ℕ => H) 2) ENNReal.ofNat_ne_top (V v)
    have h2 := h1.mapL (ContinuousLinearMap.adjoint V)
    have h3 : ContinuousLinearMap.adjoint V (V v) = K.starProjection v := by
      refine ext_inner_left ℂ fun u => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hVV]
    rw [h3] at h2
    convert h2 using 1
    funext x
    simp only [htdef, ContinuousLinearMap.comp_apply, hSadj, hSapp]
  -- `t_x ∈ A'`
  have hform : ∀ c ∈ A, ∀ x (u v : H),
      ⟪(V u) x, (V (c v)) x⟫_ℂ = ⟪(V (star c u)) x, (V v) x⟫_ℂ := by
    intro c hc x u v
    refine hdense.induction_on₂
      (p := fun u v => ⟪(V u) x, (V (c v)) x⟫_ℂ = ⟪(V (star c u)) x, (V v) x⟫_ℂ) ?_ ?_ u v
    · have hev : Continuous fun y : lp (fun _ : ι => lp (fun _ : ℕ => H) 2) 2 => y x :=
        (lp.evalCLM ℂ (fun _ : ι => lp (fun _ : ℕ => H) 2) 2 x).continuous
      refine isClosed_eq ?_ ?_
      · exact ((hev.comp V.continuous).comp continuous_fst).inner
          ((hev.comp V.continuous).comp (c.continuous.comp continuous_snd))
      · exact ((hev.comp V.continuous).comp ((star c).continuous.comp continuous_fst)).inner
          ((hev.comp V.continuous).comp continuous_snd)
    · rintro ⟨a, w⟩ ⟨b, w'⟩
      rw [he, he]
      dsimp only
      have e1 : c ((b : H →L[ℂ] H) Ω + (w' : H)) =
          ((⟨c * b, hmul c hc _ b.2⟩ : ↥A.toStarSubalgebra) : H →L[ℂ] H) Ω +
            ((⟨c w', hKperp c hc _ w'.2⟩ : ↥Kᗮ) : H) := by
        simp [map_add]
      have e2 : star c ((a : H →L[ℂ] H) Ω + (w : H)) =
          ((⟨star c * a, hmul _ (hstar c hc) _ a.2⟩ : ↥A.toStarSubalgebra) : H →L[ℂ] H) Ω +
            ((⟨star c w, hKperp _ (hstar c hc) _ w.2⟩ : ↥Kᗮ) : H) := by
        simp [map_add]
      rw [e1, e2, hVe, hVe, hVe, hVe, hWx, hWx]
      congr 1
      simp only [star_mul, star_star, mul_assoc]
  have hcomm_t : ∀ c ∈ A, ∀ x, c * t x = t x * c := by
    intro c hc x
    ext v
    refine ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ht_inner, ht_inner, hform c hc]
  -- `p` and `q` commute with `A`
  have hpc : ∀ c ∈ A, ∀ v, K.starProjection (c v) = c (K.starProjection v) := by
    intro c hc v
    conv_lhs => rw [← K.starProjection_add_starProjection_orthogonal v]
    rw [map_add, map_add,
      Submodule.starProjection_eq_self_iff.mpr (hKinv c hc _ (K.starProjection_apply_mem v)),
      (Submodule.starProjection_apply_eq_zero_iff (K := K)).mpr
        (hKperp c hc _ (Kᗮ.starProjection_apply_mem v)), add_zero]
  have hqc : ∀ c ∈ A, ∀ v, Kᗮ.starProjection (c v) = c (Kᗮ.starProjection v) := by
    intro c hc v
    rw [Submodule.starProjection_orthogonal', ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply,
      hpc c hc, map_sub]
  -- the weights `r_x = ωx x 1`
  have hr : ∀ x, HasSum (fun n => ‖ξ x n‖ ^ 2) (ωx x 1).re := by
    intro x
    have := hsq 1 hone x
    simpa using this
  have hr0 : ∀ x, 0 ≤ (ωx x 1).re := fun x => (hr x).nonneg (fun n => sq_nonneg _)
  have hrsum : HasSum (fun x => (ωx x 1).re) 1 := by
    have := hsqsum 1 hone
    simpa [hΩ] using this
  have hΩK : Ω ∈ K := by simpa using hAK 1 hone
  have hqΩ : Kᗮ.starProjection Ω = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hΩK
  have hV1 : V Ω = W ⟨1, hone⟩ := by simpa using hVa 1 hone
  have hqpos : (Kᗮ.starProjection).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mp isStarProjection_starProjection.nonneg
  refine ⟨fun x => t x + (((ωx x 1).re : ℝ) : ℂ) • Kᗮ.starProjection,
    ⟨fun x => ⟨?_, ?_⟩, fun v => ?_⟩, fun x a ha => ?_⟩
  · -- membership in `A'`
    rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    have hgq : g * Kᗮ.starProjection = Kᗮ.starProjection * g := by
      ext v
      simp only [ContinuousLinearMap.mul_apply]
      exact (hqc g hg v).symm
    rw [mul_add, add_mul, hcomm_t g hg x, mul_smul_comm, smul_mul_assoc, hgq]
  · -- positivity
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact (ht_pos x).add (hqpos.smul_of_nonneg (Complex.zero_le_real.mpr (hr0 x)))
  · -- `Σ_x b_x = 1` strongly
    have h1 := hsum_t v
    have h2 : HasSum (fun x => (((ωx x 1).re : ℝ) : ℂ) • Kᗮ.starProjection v)
        (((1 : ℝ) : ℂ) • Kᗮ.starProjection v) :=
      (Complex.hasSum_ofReal.mpr hrsum).smul_const _
    have h3 := h1.add h2
    rw [Complex.ofReal_one, one_smul, K.starProjection_add_starProjection_orthogonal v] at h3
    convert h3 using 1
    · funext x
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    · simp
  · -- the steering formula
    simp only [vecState, ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hqΩ, smul_zero, add_zero]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ht_inner, hVa _ (hstar a ha), hV1, hWx]
    simp
