-- Prove2me | solution 1 for KleeWalkup67.FiveStep.adj_of_extremePoints_faceOf_row
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:11:32.892877+00:00
-- url     : https://prove2.me/submissions/d29be8bb-6903-4c9d-be3a-3b1491763782

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_4d.hex_bc.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_faceOf_row

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma convex_Hpoly_adj {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have hxi : ⟪a i, x⟫ ≤ b i := hx i
  have hyi : ⟪a i, y⟫ ≤ b i := hy i
  have hcalc : ⟪a i, s • x + t • y⟫ = s * ⟪a i, x⟫ + t * ⟪a i, y⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  rw [hcalc]
  have h1 : s * ⟪a i, x⟫ ≤ s * b i := mul_le_mul_of_nonneg_left hxi hs
  have h2 : t * ⟪a i, y⟫ ≤ t * b i := mul_le_mul_of_nonneg_left hyi ht
  have h3 : s * b i + t * b i = b i := by
    have : s * b i + t * b i = (s + t) * b i := by ring
    rw [this, hst, one_mul]
  linarith

lemma isClosed_Hpoly_adj {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have hset : Hirsch.Hpoly a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by
    ext x
    simp [Hirsch.Hpoly, Set.mem_iInter]
  rw [hset]
  exact isClosed_iInter (fun i => isClosed_le (by fun_prop) continuous_const)

lemma convex_faceOf_adj {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : Convex ℝ (faceOf a b I) := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_Hpoly_adj a b hx.1 hy.1 hs ht hst, ?_⟩
  intro i hi
  have hx' : ⟪a i, x⟫ = b i := hx.2 i hi
  have hy' : ⟪a i, y⟫ = b i := hy.2 i hi
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx', hy']
  linear_combination (b i) * hst

lemma isClosed_faceOf_adj {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsClosed (faceOf a b I) := by
  have hset : faceOf a b I = Hirsch.Hpoly a b ∩ ⋂ i ∈ I, {x | ⟪a i, x⟫ = b i} := by
    ext x
    simp [faceOf, Set.mem_iInter]
  rw [hset]
  refine IsClosed.inter (isClosed_Hpoly_adj a b) ?_
  exact isClosed_biInter (fun i _ => isClosed_eq (by fun_prop) continuous_const)

/-- A face of an H-polyhedron is an extreme subset of it. -/
lemma isExtreme_faceOf_adj {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsExtreme ℝ (Hirsch.Hpoly a b) (faceOf a b I) := by
  refine ⟨fun x hx => hx.1, ?_⟩
  intro x hxP y hyP z hzK hzopen
  rw [openSegment_eq_image ℝ] at hzopen
  obtain ⟨θ, hθ, hθz⟩ := hzopen
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  refine ⟨hxP, ?_⟩
  intro j hj
  have hzj : ⟪a j, z⟫ = b j := hzK.2 j hj
  have hxj : ⟪a j, x⟫ ≤ b j := hxP j
  have hyj : ⟪a j, y⟫ ≤ b j := hyP j
  rw [← hθz, inner_add_right, inner_smul_right, inner_smul_right] at hzj
  have hcomb : (1 - θ) * (b j - ⟪a j, x⟫) + θ * (b j - ⟪a j, y⟫) = 0 := by nlinarith
  have h1 : (1 - θ) * (b j - ⟪a j, x⟫) = 0 := by
    nlinarith [mul_nonneg hθ0.le (by linarith : 0 ≤ b j - ⟪a j, y⟫)]
  have h2 : b j - ⟪a j, x⟫ = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact h
  linarith

/-- **Adjacency of the two vertices of an edge.**  If `p ≠ q` are extreme points of the
row face `faceOf c e {i}`, then the segment `[p, q]` is an extreme subset of `Hpoly c e`:
`p` and `q` are adjacent. -/
theorem adj_of_extremePoints_faceOf_row_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e) (hb : Bornology.IsBounded (Hirsch.Hpoly c e))
    (i : Fin n) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Set.extremePoints ℝ (faceOf c e {i}))
    (hq : q ∈ Set.extremePoints ℝ (faceOf c e {i})) (hpq : p ≠ q) :
    Hirsch.Adj (Hirsch.Hpoly c e) p q := by
  set K : Set (EuclideanSpace ℝ (Fin 2)) := faceOf c e {i} with hKdef
  have hKconv : Convex ℝ K := convex_faceOf_adj c e {i}
  have hKclosed : IsClosed K := isClosed_faceOf_adj c e {i}
  have hKbdd : Bornology.IsBounded K := hb.subset (fun x hx => hx.1)
  have hKcomp : IsCompact K := (Metric.isCompact_iff_isClosed_bounded).mpr ⟨hKclosed, hKbdd⟩
  have hncard : (Set.extremePoints ℝ K).ncard = 2 :=
    (ncard_extremePoints_faceOf_row c e hf hb i).1
  have hE : Set.extremePoints ℝ K = {p, q} := by
    have hsub : ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Set.extremePoints ℝ K := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
    have hEfin : (Set.extremePoints ℝ K).Finite :=
      Set.finite_of_ncard_ne_zero (by rw [hncard]; norm_num)
    have heq : ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) = Set.extremePoints ℝ K := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ hEfin
      rw [Set.ncard_pair hpq, hncard]
    exact heq.symm
  have hch : convexHull ℝ (Set.extremePoints ℝ K) = segment ℝ p q := by
    rw [hE, convexHull_pair]
  have hcl := closure_convexHull_extremePoints hKcomp hKconv
  rw [hch] at hcl
  have hsegcompact : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image ℝ]
    exact isCompact_Icc.image (by fun_prop)
  have hKseg : K = segment ℝ p q := by
    rw [← hcl, hsegcompact.isClosed.closure_eq]
  refine ⟨hpq, ?_⟩
  rw [← hKseg]
  exact isExtreme_faceOf_adj c e {i}

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Adjacency of the two vertices of an edge.**  If `p ≠ q` are extreme points of the
row face `faceOf c e {i}` of a bounded 2-dimensional facet presentation, then `p` and `q`
are adjacent in `Hpoly c e`: the segment `[p, q]` is the face, hence an extreme subset. -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) (i : Fin n)
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Set.extremePoints ℝ (KleeWalkup67.FiveStep.faceOf c e {i}))
    (hq : q ∈ Set.extremePoints ℝ (KleeWalkup67.FiveStep.faceOf c e {i})) (hpq : p ≠ q) :
    Hirsch.Adj (Hirsch.Hpoly c e) p q :=
  adj_of_extremePoints_faceOf_row_aux c e hf hb i hp hq hpq