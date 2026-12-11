-- Prove2me | solution 1 for DRSub4633.lemma_3_2_i
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:40:42.29984+00:00
-- url     : https://prove2.me/submissions/e49ada64-5330-45d9-831b-ba867afce55b

import Definitions.hex_ef.hex_4f.Def_GeomDRSub_IsDRSubmodular
import Definitions.hex_df.hex_04.Def_GeomDRSub_gradQ

open Set GeomDRSub
open scoped BigOperators

private theorem directional_derivative {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (p v : EuclideanSpace ℝ (Fin d)) :
    fderivWithin ℝ f (cube d) p v = ∑ i, pd f i p * v i := by
  have hv : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  conv_lhs => rw [← hv]
  simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul, pd, mul_comm]

private theorem segment_estimates {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsDRSubmodular f) (x v : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ cube d) (hxv : x + v ∈ cube d)
    (hv : (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => f (x + t • v)) ∧
      f (x + v) ≤ f x + inner ℝ (gradQ f x) v := by
  let interval := Icc (0 : ℝ) 1
  let path (t : ℝ) := x + t • v
  let g := f ∘ path
  let slope (t : ℝ) := ∑ i, pd f i (path t) * v i
  have hpath : MapsTo path interval (cube d) := by
    intro t ht i
    have hxv' := hxv i
    have hcoord : path t i = (1 - t) * x i + t * ((x + v) i) := by
      simp only [path, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcoord]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx i).1)
        (mul_nonneg ht.1 hxv'.1), ?_⟩
    calc
      (1 - t) * x i + t * (x + v) i ≤ (1 - t) * 1 + t * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hxv'.2 ht.1)
      _ = 1 := by ring
  have hpath' (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : ContinuousOn g interval :=
    hf.1.continuousOn.comp (fun t _ => (hpath' t).continuousAt.continuousWithinAt) hpath
  have hderiv (t : ℝ) (ht : t ∈ interior interval) : HasDerivAt g (slope t) t := by
    have hd := (hf.1.differentiableOn (by norm_num) _ (hpath (interior_subset ht))).hasFDerivWithinAt
    have hc := (hd.comp_hasDerivWithinAt t (hpath' t).hasDerivWithinAt hpath).hasDerivAt
      (Filter.mem_of_superset (isOpen_interior.mem_nhds ht) interior_subset)
    simpa only [slope, directional_derivative] using hc
  -- Both coordinate signs make each term of the directional derivative antitone.
  have hanti : AntitoneOn slope interval := by
    intro s hs t ht hst
    apply Finset.sum_le_sum
    intro i _
    rcases hv with hpos | hneg
    · have horder (j : Fin d) : path s j ≤ path t j := by
        simpa only [path, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_le_add_iff_left] using
          mul_le_mul_of_nonneg_right hst (hpos j)
      exact mul_le_mul_of_nonneg_right (hf.2 _ (hpath hs) _ (hpath ht) horder i) (hpos i)
    · have horder (j : Fin d) : path t j ≤ path s j := by
        simpa only [path, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_le_add_iff_left] using
          mul_le_mul_of_nonpos_right hst (hneg j)
      exact mul_le_mul_of_nonpos_right (hf.2 _ (hpath ht) _ (hpath hs) horder i) (hneg i)
  have hdiff : DifferentiableOn ℝ g (interior interval) :=
    fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt
  have hconv : Convex ℝ interval := convex_Icc _ _
  refine ⟨AntitoneOn.concaveOn_of_deriv hconv hcont hdiff ?_, ?_⟩
  · intro s hs t ht hst
    change deriv g t ≤ deriv g s
    rw [(hderiv s hs).deriv, (hderiv t ht).deriv]
    exact hanti (interior_subset hs) (interior_subset ht) hst
  · have h0 : (0 : ℝ) ∈ interval := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ interval := ⟨zero_le_one, le_rfl⟩
    have hbound (t : ℝ) (ht : t ∈ interior interval) : deriv g t ≤ slope 0 := by
      rw [(hderiv t ht).deriv]
      exact hanti h0 (interior_subset ht) (interior_subset ht).1
    have hsecant := hconv.image_sub_le_mul_sub_of_deriv_le hcont hdiff hbound 0 h0 1 h1 zero_le_one
    have hinner : slope 0 = inner ℝ (gradQ f x) v := by
      simp [slope, path, PiLp.inner_apply, gradQ, mul_comm]
    rw [hinner] at hsecant
    simp only [g, Function.comp_apply, path, one_smul, zero_smul, add_zero, sub_zero,
      mul_one] at hsecant
    linarith

theorem solution {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : GeomDRSub.IsDRSubmodular f) :
    (∀ x v : EuclideanSpace ℝ (Fin d), x ∈ GeomDRSub.cube d → x + v ∈ GeomDRSub.cube d →
      ((∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0)) →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun r : ℝ => f (x + r • v))) ∧
    (∀ x ∈ GeomDRSub.cube d, ∀ y ∈ GeomDRSub.cube d, ((∀ i, x i ≤ y i) ∨ (∀ i, y i ≤ x i)) →
      f y ≤ f x + inner ℝ (GeomDRSub.gradQ f x) (y - x)) := by
  refine ⟨fun x v hx hxv hv => (segment_estimates hf x v hx hxv hv).1, ?_⟩
  intro x hx y hy hxy
  have hend : x + (y - x) = y := by abel
  have hv : (∀ i, 0 ≤ (y - x) i) ∨ (∀ i, (y - x) i ≤ 0) := by
    rcases hxy with hxy | hyx
    · exact Or.inl fun i => sub_nonneg.mpr (hxy i)
    · exact Or.inr fun i => sub_nonpos.mpr (hyx i)
  simpa only [hend] using (segment_estimates hf x (y - x) hx (hend.symm ▸ hy) hv).2
