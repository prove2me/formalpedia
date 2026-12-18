-- Prove2me | solution 1 for TargetingNoTransfers.corollary_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:59.035365+00:00
-- url     : https://prove2.me/submissions/1c3d763e-95ed-447c-920c-7736a64783e3

import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open TargetingNoTransfers MeasureTheory Set
open Filter hiding mk
open scoped Topology RealInnerProductSpace

private lemma vertex {N} (i : Fin N) : basisVec i ∈ simplex N := by
  constructor
  · intro j; simp [basisVec,mk]; split <;> norm_num
  · simp [basisVec,mk]

private lemma prod_inner {N} (x y : Pt N) : dot x y = inner ℝ x y := by
  simp [dot,PiLp.inner_apply,Real.inner_apply,mul_comm]

private def inDirections {N} (θ : Pt N) : Prop :=
  ∀ v ∈ tangentSpace N, ∀ᶠ t : ℝ in 𝓝 0, θ + t • v ∈ simplex N

private lemma inside {N} {θ : Pt N} (h : θ ∈ relInterior N) : inDirections θ := by
  intro v hv
  have H (i : Fin N) : ∀ᶠ t : ℝ in 𝓝 0, 0 < θ i + t*v i := by
    apply ContinuousAt.eventually_lt (f := fun _ : ℝ => 0) continuousAt_const (by fun_prop)
    simpa using h.1 i
  filter_upwards [eventually_all.mpr H] with t ht
  refine ⟨fun i => (ht i).le,?_⟩
  simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,h.2,
    show ∑ j, v j = 0 from hv]

private lemma allocation_bound {N} (U : Pt N → ℝ) (x : Pt N → Pt N)
    (hx : IsAllocation x) (hi : IsIC x) (he : ∀ θ ∈ simplex N, U θ = dot θ (x θ)) :
    ∃ K : NNReal, ∀ θ ∈ simplex N, ‖x θ‖ ≤ K := by
  let H : Fin N → ℝ := fun i => U (basisVec i)
  have hc : IsCompact (mk '' Icc (0 : Fin N → ℝ) H) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨B,hB⟩ := hc.bddAbove_image continuous_norm.continuousOn
  refine ⟨⟨max B 0,le_max_right _ _⟩,fun θ ht => (hB ?_).trans (le_max_left ..)⟩
  refine ⟨_,⟨(x θ).ofLp,⟨hx θ ht,?_⟩,rfl⟩,rfl⟩
  intro i
  dsimp [H]
  rw [he _ (vertex i)]
  simpa [dot,basisVec,mk,ite_mul] using hi _ (vertex i) θ ht

private lemma gradient_rule {N} (U : Pt N → ℝ) (x : Pt N → Pt N)
    (hi : IsIC x) (he : ∀ θ ∈ simplex N, U θ = dot θ (x θ)) (θ : Pt N)
    (ht : θ ∈ simplex N) (hd : inDirections θ) (hg : ∃ w, IsIntrinsicGrad U θ w) :
    x θ = xU U θ := by
  have hw : IsIntrinsicGrad U θ (gradH U θ) := by unfold gradH; rw [dif_pos hg]; exact hg.choose_spec
  ext i
  let v := basisVec i - θ
  have hv : v ∈ tangentSpace N := by
    change ∑ j, (basisVec i j-θ j) = 0
    simp [Finset.sum_sub_distrib,(vertex i).2,ht.2]
  have hd' (t : ℝ) : dot (θ+t • v) (x θ) = dot θ (x θ)+t*dot v (x θ) := by
    simp [dot,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hm : IsLocalMin (fun t : ℝ => U (θ+t • v)-(dot θ (x θ)+t*dot v (x θ))) 0 := by
    filter_upwards [hd v hv] with t ht'
    simp only [zero_smul,add_zero,zero_mul,he θ ht,sub_self]
    rw [← hd',he _ ht']; exact sub_nonneg.mpr (hi _ ht' θ ht)
  have hl := hm.hasDerivAt_eq_zero ((hw.2 v hv).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const (dot v (x θ))).const_add (dot θ (x θ))))
  have hg' : dot (gradH U θ) v = gradH U θ i - dot (gradH U θ) θ := by
    simp [dot,v,basisVec,mk,mul_sub,mul_ite,Finset.sum_sub_distrib]
  have hx' : dot v (x θ) = x θ i - dot θ (x θ) := by
    simp [dot,v,basisVec,mk,sub_mul,ite_mul,Finset.sum_sub_distrib]
  rw [hg',hx'] at hl
  simp [xU,ones,mk,he θ ht]
  linarith

private abbrev T (N : ℕ) := tangentSubspace N
private def aff {N} [NeZero N] (t : T N) : Pt N := basisVec (0 : Fin N)+(t : Pt N)

private lemma chart_isometry {N} [NeZero N] : Isometry (aff (N := N)) :=
  (isometry_add_left (basisVec (0 : Fin N))).comp isometry_subtype_coe

private lemma chart_dim {N} [NeZero N] : Module.finrank ℝ (T N) = N-1 := by
  let f : Pt N →ₗ[ℝ] ℝ := {
    toFun := fun v => ∑ i, v i
    map_add' := by simp [Finset.sum_add_distrib]
    map_smul' := by simp [Finset.mul_sum] }
  have hn : f ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun h (basisVec (0:Fin N))
    change ∑ i, basisVec (0:Fin N) i = 0 at hh
    rw [(vertex 0).2] at hh; norm_num at hh
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change Module.finrank ℝ (T N) + 1 = Module.finrank ℝ (Pt N) at hd
  simp at hd
  omega

private lemma chart_ae {N} [NeZero N] (p : Pt N → Prop)
    (h : ∀ᵐ t ∂(μH[(Module.finrank ℝ (T N) : ℝ)] : Measure (T N)), aff t ∈ simplex N → p (aff t)) :
    ∀ᵐ θ ∂((volH N).restrict (simplex N)), p θ := by
  let d := Module.finrank ℝ (T N)
  have hs : MeasurableSet (simplex N) := by
    have e : simplex N = mk '' stdSimplex ℝ (Fin N) := by
      ext θ
      exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
    rw [e]
    exact ((isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)).measurableSet
  have hsub : simplex N ⊆ range (aff (N := N)) := by
    intro θ ht
    let b := basisVec (0:Fin N)
    refine ⟨⟨θ-b,?_⟩,by simp [aff,b]⟩
    change ∑ i, (θ i - b i) = 0
    simp [Finset.sum_sub_distrib,ht.2,b,(vertex 0).2]
  have hm := chart_isometry (N := N)
  have ha : ∀ᵐ θ ∂Measure.map aff (μH[(d:ℝ)] : Measure (T N)), θ ∈ simplex N → p θ :=
    hm.isClosedEmbedding.measurableEmbedding.ae_map_iff.mpr h
  rw [hm.map_hausdorffMeasure (.inl (by positivity))] at ha
  have hb := (ae_restrict_iff' hs).mpr ha
  rw [Measure.restrict_restrict_of_subset hsub] at hb
  unfold volH hausdorffNorm
  rw [← chart_dim (N := N), Measure.restrict_smul]
  exact Measure.ae_smul_measure hb _

private lemma chart_ae_grad {N} [NeZero N] {U : Pt N → ℝ} {K : NNReal} (hu : LipschitzOnWith K U (simplex N)) :
    ∀ᵐ θ ∂((volH N).restrict (simplex N)), θ ∈ simplex N ∧ inDirections θ ∧ ∃ w, IsIntrinsicGrad U θ w := by
  obtain ⟨g,hl,he⟩ := hu.extend_real
  let S : Set (T N) := aff ⁻¹' simplex N
  have hconv : Convex ℝ S := by
    intro t ht z hz a b ha hb hab
    have h (i : Fin N) : aff (a • t+b • z) i = a*aff t i+b*aff z i := by
      change basisVec 0 i + (a*(t:Pt N) i + b*(z:Pt N) i) = a*(basisVec 0 i+(t:Pt N) i)+b*(basisVec 0 i+(z:Pt N) i)
      linear_combination -(basisVec (0 : Fin N) i)*hab
    exact ⟨fun i => by rw [h]; exact add_nonneg (mul_nonneg ha (ht.1 i)) (mul_nonneg hb (hz.1 i)),
      by simp_rw [h]; rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ht.2,hz.2]; simpa⟩
  let ν : Measure (T N) := μH[(Module.finrank ℝ (T N) : ℝ)]
  have hz : ∀ᵐ t ∂ν, t ∉ frontier S := measure_eq_zero_iff_ae_notMem.mp (hconv.addHaar_frontier ν)
  apply chart_ae
  filter_upwards [hz,(hl.comp chart_isometry.lipschitz).ae_differentiableAt (μ := ν)] with t ht hd ht'
  have hint : t ∈ interior S := by by_contra hn; exact ht ⟨subset_closure ht',hn⟩
  have evt (v : T N) : ∀ᶠ a : ℝ in 𝓝 0, t+a • v ∈ S := by
    have hc : ContinuousAt (fun a : ℝ => t+a • v) 0 := by fun_prop
    exact hc.eventually (by simpa using mem_interior_iff_mem_nhds.mp hint)
  have affline (v : T N) (a : ℝ) : aff (t+a • v) = aff t+a • (v : Pt N) := by
    simp [aff,add_assoc]
  refine ⟨ht',fun v hv => (evt ⟨v,hv⟩).mono fun a ha => ?_,?_⟩
  · rwa [← affline (⟨v,hv⟩ : T N)]
  let L := fderiv ℝ (g ∘ aff) t
  let w := (InnerProductSpace.toDual ℝ (T N)).symm L
  refine ⟨w,w.property,fun v hv => ?_⟩
  let v' : T N := ⟨v,hv⟩
  have hL : dot (w : Pt N) v = L v' := by
    rw [prod_inner]; exact InnerProductSpace.toDual_symm_apply (x := v') (y := L)
  rw [hL]
  have hD : HasDerivAt (fun a : ℝ => t+a • v') v' 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v').const_add t
  have hd' : HasFDerivAt (g ∘ aff) L (t+ (0:ℝ) • v') := by simpa [L] using hd.hasFDerivAt
  apply (hd'.comp_hasDerivAt 0 hD).congr_of_eventuallyEq
  filter_upwards [evt v'] with a ha
  change U (aff t + a • v) = g (aff (t+a • v'))
  rw [← affline v']; exact he ha

theorem solution {N : ℕ} (hN : 2 ≤ N) (U : Pt N → ℝ) (x : Pt N → Pt N)
    (hx : IsAllocation x) (hIC : IsIC x) (hU : ∀ θ ∈ simplex N, U θ = dot θ (x θ)) :
    (∃ K : NNReal, LipschitzOnWith K U (simplex N)) ∧
    (∀ θ ∈ relInterior N, (∃ w, IsIntrinsicGrad U θ w) → ∀ i, 0 ≤ xU U θ i) ∧
    (∃ M : ℝ, ∀ θ ∈ relInterior N, (∃ w, IsIntrinsicGrad U θ w) → ‖xU U θ‖ ≤ M) ∧
    (∀ᵐ θ ∂((volH N).restrict (simplex N)),
      (∃ w, IsIntrinsicGrad U θ w) ∧ U θ = dot θ (xU U θ)) ∧
    (∀ x' : Pt N → Pt N, IsAllocation x' → IsIC x' → (∀ θ ∈ simplex N, U θ = dot θ (x' θ)) →
      x' =ᵐ[(volH N).restrict (simplex N)] xU U) := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨K,hK⟩ := allocation_bound U x hx hIC hU
  have side (a b : Pt N) (ha : a ∈ simplex N) (hb : b ∈ simplex N) : U a-U b ≤ K*dist a b := by
    have h := hIC b hb a ha
    rw [← hU b hb] at h
    rw [hU a ha,dist_eq_norm]
    have hh := real_inner_le_norm (a-b) (x a)
    rw [← prod_inner] at hh
    have e : dot (a-b) (x a) = dot a (x a)-dot b (x a) := by simp [dot,sub_mul,Finset.sum_sub_distrib]
    linarith only [h,hh,e,mul_le_mul_of_nonneg_left (hK a ha) (norm_nonneg (a-b))]
  have lip : LipschitzOnWith K U (simplex N) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [Real.dist_eq,abs_le]
    constructor
    · have h := side b a hb ha; rw [dist_comm] at h; linarith
    · exact side a b ha hb
  have aeG := chart_ae_grad lip
  have inc {θ : Pt N} (h : θ ∈ relInterior N) : θ ∈ simplex N := ⟨fun i => (h.1 i).le,h.2⟩
  refine ⟨⟨K,lip⟩,fun θ ht hg => ?_,⟨K,fun θ ht hg => ?_⟩,?_,?_⟩
  · rw [← gradient_rule _ _ hIC hU _ (inc ht) (inside ht) hg]; exact hx _ (inc ht)
  · rw [← gradient_rule _ _ hIC hU _ (inc ht) (inside ht) hg]; exact hK _ (inc ht)
  · filter_upwards [aeG] with θ ⟨ht,hd,hg⟩
    exact ⟨hg,(hU _ ht).trans (congrArg _ (gradient_rule _ _ hIC hU _ ht hd hg))⟩
  · intro y _ hy he
    filter_upwards [aeG] with θ ⟨ht,hd,hg⟩
    exact gradient_rule _ _ hy he _ ht hd hg
