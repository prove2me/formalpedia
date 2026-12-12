-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P05.spectral_general
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:52:29.73172+00:00
-- url     : https://prove2.me/submissions/1622d6c2-8432-4aa0-9d53-5ff449f29f4c

import Definitions.hex_40.hex_f0.Def_QAlgorithms_Papers_Independent_Claimed50_P05
import Theorems.hex_49.hex_aa.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_coordinate_uniqueness
import Theorems.hex_d2.hex_38.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_first_properties
import Theorems.hex_36.hex_fc.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_null_characterizations
import Theorems.hex_53.hex_ba.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_pushforward

noncomputable section

open Set Filter MeasureTheory WithLp ContinuousLinearMap WeakDual
open scoped Topology ENNReal InnerProductSpace IsMulCommutative CompactlySupported

namespace QAlgorithms.Papers.Independent.Claimed50.P05

/-! The orthogonal projection onto the graph of `A` has the canonical
transforms in its first column. Its bottom row recovers the original graph. -/

section Graphs

variable {k : Type*} [RCLike k]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

private abbrev D (H : Type*) := WithLp 2 (H × H)
local notation "End" => H →L[k] H

private def linearGraph (A : Relation H) (hA : ClosedOperator (k := k) A) : Submodule k (D H) where
  carrier := ofLp ⁻¹' A
  zero_mem' := hA.2.2.1
  add_mem' := fun hx hy => hA.2.2.2.1 _ _ _ _ hx hy
  smul_mem' := fun c _ hx => hA.2.2.2.2.1 c _ _ hx

private theorem linearGraph_closed (A : Relation H) (hA : ClosedOperator (k := k) A) :
    IsClosed (linearGraph A hA : Set (D H)) :=
  hA.2.1.preimage (WithLp.prodContinuousLinearEquiv 2 k H H).continuous

private theorem graph_orthogonal_iff (A : Relation H) (hA : ClosedOperator (k := k) A)
    (q : D H) : q ∈ (linearGraph A hA)ᗮ ↔ (-q.ofLp.2,q.ofLp.1) ∈ graphAdjoint (k := k) A := by
  rw [Submodule.mem_orthogonal]
  change (∀ u : D H, u.ofLp ∈ A → inner k u q = 0) ↔
    ∀ a b, (a,b) ∈ A → inner k a q.ofLp.1 = inner k b (-q.ofLp.2)
  constructor
  · intro h a b hmem
    have he := h (toLp 2 (a,b)) hmem
    rw [WithLp.prod_inner_apply] at he
    change inner k a q.ofLp.1 + inner k b q.ofLp.2 = 0 at he
    rw [inner_neg_right]
    exact eq_neg_of_add_eq_zero_left he
  · intro h u hu
    rw [WithLp.prod_inner_apply, h _ _ hu, inner_neg_right, neg_add_cancel]

private theorem adjoint_iff_orthogonal (A : Relation H) (hA : ClosedOperator (k := k) A) (x y : H) :
    (x,y) ∈ graphAdjoint (k := k) A ↔ toLp 2 (y,-x) ∈ (linearGraph A hA)ᗮ := by
  rw [graph_orthogonal_iff]
  change (x,y) ∈ graphAdjoint (k := k) A ↔ (-(-x),y) ∈ graphAdjoint (k := k) A
  rw [neg_neg]

private theorem adjoint_adjoint_closed_graph (A : Relation H) (hA : ClosedOperator (k := k) A) :
    graphAdjoint (k := k) (graphAdjoint (k := k) A) = A := by
  let G := linearGraph A hA
  letI : IsClosed (G : Set (D H)) := linearGraph_closed A hA
  letI : CompleteSpace G := IsClosed.completeSpace_coe
  ext ⟨a,b⟩
  change (∀ x y, (x,y) ∈ graphAdjoint (k := k) A → inner k x b = inner k y a) ↔ toLp 2 (a,b) ∈ G
  rw [← G.orthogonal_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h q hq
    have he := h (-q.ofLp.2) q.ofLp.1 ((graph_orthogonal_iff A hA q).mp hq)
    rw [inner_neg_left] at he
    rw [WithLp.prod_inner_apply]
    change inner k q.ofLp.1 a + inner k q.ofLp.2 b = 0
    rw [← he, neg_add_cancel]
  · intro h x y hxy
    have he := h (toLp 2 (y,-x)) ((adjoint_iff_orthogonal A hA x y).mp hxy)
    rw [WithLp.prod_inner_apply] at he
    change inner k y a + inner k (-x) b = 0 at he
    rw [inner_neg_left, add_neg_eq_zero] at he
    exact he.symm

private def proj (A : Relation H) (hA : ClosedOperator (k := k) A) : D H →L[k] D H :=
  letI : IsClosed (linearGraph A hA : Set (D H)) := linearGraph_closed A hA
  letI : CompleteSpace (linearGraph A hA) := IsClosed.completeSpace_coe
  (linearGraph A hA).starProjection

private theorem proj_mem (A : Relation H) (hA : ClosedOperator (k := k) A) (q : D H) :
    proj A hA q ∈ linearGraph A hA := by
  letI : IsClosed (linearGraph A hA : Set (D H)) := linearGraph_closed A hA
  letI : CompleteSpace (linearGraph A hA) := IsClosed.completeSpace_coe
  exact (linearGraph A hA).starProjection_apply_mem q

private theorem proj_orthogonal (A : Relation H) (hA : ClosedOperator (k := k) A) (q : D H) :
    q - proj A hA q ∈ (linearGraph A hA)ᗮ := by
  letI : IsClosed (linearGraph A hA : Set (D H)) := linearGraph_closed A hA
  letI : CompleteSpace (linearGraph A hA) := IsClosed.completeSpace_coe
  exact (linearGraph A hA).sub_starProjection_mem_orthogonal q

private theorem proj_eq (A : Relation H) (hA : ClosedOperator (k := k) A) {v u : D H}
    (hu : u ∈ linearGraph A hA) (hv : v - u ∈ (linearGraph A hA)ᗮ) : proj A hA v = u := by
  letI : IsClosed (linearGraph A hA : Set (D H)) := linearGraph_closed A hA
  letI : CompleteSpace (linearGraph A hA) := IsClosed.completeSpace_coe
  exact (linearGraph A hA).eq_starProjection_of_mem_orthogonal hu hv

private theorem proj_inner (A : Relation H) (hA : ClosedOperator (k := k) A) (u v : D H) :
    inner k (proj A hA u) v = inner k u (proj A hA v) := by
  letI : IsClosed (linearGraph A hA : Set (D H)) := linearGraph_closed A hA
  letI : CompleteSpace (linearGraph A hA) := IsClosed.completeSpace_coe
  exact (linearGraph A hA).starProjection_isSymmetric u v

private def tl (A : Relation H) (hA : ClosedOperator (k := k) A) : End :=
  let e := WithLp.prodContinuousLinearEquiv 2 k H H
  (fst k H H).comp (e.toContinuousLinearMap.comp
    ((proj A hA).comp (e.symm.toContinuousLinearMap.comp (inl k H H))))

private def bl (A : Relation H) (hA : ClosedOperator (k := k) A) : End :=
  let e := WithLp.prodContinuousLinearEquiv 2 k H H
  (snd k H H).comp (e.toContinuousLinearMap.comp
    ((proj A hA).comp (e.symm.toContinuousLinearMap.comp (inl k H H))))

private def tr (A : Relation H) (hA : ClosedOperator (k := k) A) : End :=
  let e := WithLp.prodContinuousLinearEquiv 2 k H H
  (fst k H H).comp (e.toContinuousLinearMap.comp
    ((proj A hA).comp (e.symm.toContinuousLinearMap.comp (inr k H H))))

private def br (A : Relation H) (hA : ClosedOperator (k := k) A) : End :=
  let e := WithLp.prodContinuousLinearEquiv 2 k H H
  (snd k H H).comp (e.toContinuousLinearMap.comp
    ((proj A hA).comp (e.symm.toContinuousLinearMap.comp (inr k H H))))

private theorem proj_l (A : Relation H) (hA : ClosedOperator (k := k) A) (x : H) :
    proj A hA (toLp 2 (x,0)) = toLp 2 (tl A hA x,bl A hA x) := rfl

private theorem proj_r (A : Relation H) (hA : ClosedOperator (k := k) A) (x : H) :
    proj A hA (toLp 2 (0,x)) = toLp 2 (tr A hA x,br A hA x) := rfl

private theorem proj_entries (A : Relation H) (hA : ClosedOperator (k := k) A) (x y : H) :
    proj A hA (toLp 2 (x,y)) = toLp 2 (tl A hA x + tr A hA y, bl A hA x + br A hA y) := by
  have h : toLp 2 (x,y) = toLp 2 (x,(0:H)) + toLp 2 ((0:H),y) := by
    apply WithLp.ofLp_injective 2
    simp
  rw [h, map_add, proj_l, proj_r]
  rfl

private theorem tl_self (A : Relation H) (hA : ClosedOperator (k := k) A) :
    star (tl A hA) = tl A hA := by
  ext x : 1
  apply ext_inner_left k
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simpa only [proj_l, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right,
      inner_zero_left, add_zero] using proj_inner A hA (toLp 2 (y,0)) (toLp 2 (x,0))

private theorem tr_eq_star_bl (A : Relation H) (hA : ClosedOperator (k := k) A) :
    star (bl A hA) = tr A hA := by
  ext x : 1
  apply ext_inner_left k
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simpa only [proj_l, proj_r, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right,
      inner_zero_left, add_zero, zero_add] using proj_inner A hA (toLp 2 (y,0)) (toLp 2 (0,x))

private theorem canonicalT_eq_tl (A : Relation H) (hA : ClosedOperator (k := k) A) :
    transformT (k := k) A = boundedGraph (tl A hA) := by
  ext ⟨x,y⟩
  change (∃ a c, a = y ∧ (∃ b, (y,b) ∈ A ∧ (b,c) ∈ graphAdjoint (k := k) A) ∧ x = a + c) ↔
    y = tl A hA x
  constructor
  · rintro ⟨a, c, ha, ⟨b,hb,hc⟩,hx⟩
    subst a x
    have h := proj_eq A hA (v := toLp 2 (y + c,0)) (u := toLp 2 (y,b)) hb (by
      rw [graph_orthogonal_iff]
      simpa using hc)
    rw [proj_l] at h
    exact (congrArg (fun q : D H => q.ofLp.1) h).symm
  · intro he
    subst y
    refine ⟨_,x - tl A hA x,rfl,⟨bl A hA x, ?_, ?_⟩, by abel⟩
    · have h := proj_mem A hA (toLp 2 (x,0))
      rwa [proj_l] at h
    · have h := (graph_orthogonal_iff A hA _).mp (proj_orthogonal A hA (toLp 2 (x,0)))
      rw [proj_l] at h
      simpa using h

private theorem canonicalS_eq_bl (A : Relation H) (hA : ClosedOperator (k := k) A) :
    transformS (k := k) A = boundedGraph (bl A hA) := by
  have h (x : H) : (tl A hA x, bl A hA x) ∈ A := by
    have he := proj_mem A hA (toLp 2 (x,0))
    rwa [proj_l] at he
  rw [transformS, canonicalT_eq_tl A hA]
  ext ⟨x,y⟩
  change (∃ v, v = tl A hA x ∧ (v,y) ∈ A) ↔ y = bl A hA x
  constructor
  · rintro ⟨_,rfl,hv⟩
    exact hA.2.2.2.2.2 _ _ _ hv (h x)
  · rintro rfl
    exact ⟨_,rfl,h x⟩

private theorem transformT_adjoint_eq {A : Relation H} (hA : Normal (k := k) A) :
    transformT (k := k) (graphAdjoint (k := k) A) = transformT (k := k) A := by
  unfold transformT
  rw [adjoint_adjoint_closed_graph A hA.1, hA.2.2]

private theorem br_eq_of_normal {A : Relation H} (hA : Normal (k := k) A) (x : H) :
    br A hA.1 x = x - tl A hA.1 x := by
  have hm := proj_mem A hA.1 (toLp 2 (0,x))
  rw [proj_r] at hm
  have hr := (graph_orthogonal_iff A hA.1 _).mp (proj_orthogonal A hA.1 (toLp 2 (0,x)))
  rw [proj_r] at hr
  have hr' : (x - br A hA.1 x, tr A hA.1 x) ∈ graphAdjoint (k := k) A := by
    intro a b hab
    have he := hr a b hab
    change inner k a (0 - tr A hA.1 x) = inner k b (-(x - br A hA.1 x)) at he
    rw [zero_sub, inner_neg_right, inner_neg_right, neg_inj] at he
    exact he
  have h : (x, x - br A hA.1 x) ∈ transformT (k := k) (graphAdjoint (k := k) A) := by
    refine ⟨_, br A hA.1 x, rfl, ⟨_,hr',?_⟩, by change x = (x - br A hA.1 x) + br A hA.1 x; abel⟩
    rwa [adjoint_adjoint_closed_graph A hA.1]
  rw [transformT_adjoint_eq hA, canonicalT_eq_tl A hA.1] at h
  change x - br A hA.1 x = tl A hA.1 x at h
  rw [← h]; abel

private theorem bl_self_of_self {A : Relation H} (hA : Normal (k := k) A)
    (hself : graphAdjoint (k := k) A = A) : star (bl A hA.1) = bl A hA.1 := by
  rw [tr_eq_star_bl]
  ext x : 1
  have hm := proj_mem A hA.1 (toLp 2 (x,0))
  rw [proj_l] at hm
  have hr := (graph_orthogonal_iff A hA.1 _).mp (proj_orthogonal A hA.1 (toLp 2 (x,0)))
  rw [proj_l] at hr
  have hb : (bl A hA.1 x, x - tl A hA.1 x) ∈ A := by
    have he := fun q => congrArg (fun S : Set (H × H) => q ∈ S) hself
    simpa using (he _).mp hr
  have he := proj_eq A hA.1 (v := toLp 2 (0,x)) (u := toLp 2 (bl A hA.1 x,x-tl A hA.1 x)) hb (by
    rw [graph_orthogonal_iff]
    have h := hA.1.2.2.2.2.1 (-1 : k) _ _ hm
    have h' : (-tl A hA.1 x, -bl A hA.1 x) ∈ A := by simpa using h
    have h'' := (congrArg (fun S : Set (H × H) => (-tl A hA.1 x, -bl A hA.1 x) ∈ S) hself).mpr h'
    simpa [sub_sub_cancel] using h'' )
  rw [proj_r] at he
  exact congrArg (fun v : D H => v.ofLp.1) he

private theorem dense_inner_zero {A : Relation H} (hA : Dense (graphDomain A)) (u : H)
    (h : ∀ a b, (a,b) ∈ A → inner k a u = 0) : u = 0 := by
  apply hA.eq_zero_of_inner_right k
  rintro a ⟨b,hb⟩
  exact h a b hb

private theorem tl_injective {A : Relation H} (hA : Normal (k := k) A) :
    Function.Injective (tl A hA.1) := by
  have hker (v : H) (hv : tl A hA.1 v = 0) : v = 0 := by
    have hm := proj_mem A hA.1 (toLp 2 (v,0))
    rw [proj_l] at hm
    change (tl A hA.1 v, bl A hA.1 v) ∈ A at hm
    rw [hv] at hm
    have hb := hA.1.2.2.2.2.2 0 _ _ hm hA.1.2.2.1
    have hh := proj_orthogonal A hA.1 (toLp 2 (v,0))
    rw [proj_l, hv, hb] at hh
    change toLp 2 (v, 0) - 0 ∈ _ at hh
    rw [sub_zero] at hh
    apply dense_inner_zero (k := k) hA.2.1
    intro a b hab
    have hh' := ((linearGraph A hA.1).mem_orthogonal _).mp hh (toLp 2 (a,b)) hab
    simpa [WithLp.prod_inner_apply] using hh'
  intro x y he
  exact sub_eq_zero.mp (hker _ (by rw [map_sub, he, sub_self]))

private theorem normal_graph_iff {A : Relation H} (hA : Normal (k := k) A) (x y : H) :
    (x,y) ∈ A ↔ tl A hA.1 y = bl A hA.1 x := by
  constructor
  · intro h
    have hp := proj_eq A hA.1 (v := toLp 2 (x,y)) (u := toLp 2 (x,y)) h (by simp)
    rw [proj_entries, br_eq_of_normal hA] at hp
    have he : bl A hA.1 x + (y - tl A hA.1 y) = y := congrArg (fun v : D H => v.ofLp.2) hp
    calc
      tl A hA.1 y = y - (y - tl A hA.1 y) := by abel
      _ = bl A hA.1 x := by nth_rw 1 [← he]; abel
  · intro h
    have hh := proj_orthogonal A hA.1 (toLp 2 (x,y))
    rw [proj_entries, br_eq_of_normal hA, ← h] at hh
    have hr : toLp 2 (x,y) - toLp 2 (tl A hA.1 x + tr A hA.1 y, tl A hA.1 y + (y - tl A hA.1 y)) =
        toLp 2 (x - (tl A hA.1 x + tr A hA.1 y),0) := by
      apply WithLp.ofLp_injective 2
      change (_ , y - (tl A hA.1 y + (y - tl A hA.1 y))) = (_ , 0)
      congr 1
      abel
    rw [hr] at hh
    have hz : x - (tl A hA.1 x + tr A hA.1 y) = 0 := by
      apply dense_inner_zero (k := k) hA.2.1
      intro a b hab
      have hh' := ((linearGraph A hA.1).mem_orthogonal _).mp hh (toLp 2 (a,b)) hab
      simpa [WithLp.prod_inner_apply] using hh'
    have hp := proj_mem A hA.1 (toLp 2 (x,y))
    rw [proj_entries, br_eq_of_normal hA, ← sub_eq_zero.mp hz, ← h] at hp
    have hcancel : tl A hA.1 y + (y - tl A hA.1 y) = y := by abel
    rwa [hcancel] at hp

private theorem bl_commutes_tl {A : Relation H} (hA : Normal (k := k) A) :
    Commute (bl A hA.1) (tl A hA.1) := by
  apply ContinuousLinearMap.ext
  intro x
  exact ((normal_graph_iff hA _ _).mp (by
    have hm := proj_mem A hA.1 (toLp 2 (x,0))
    rwa [proj_l] at hm)).symm

private theorem bl_normal {A : Relation H} (hA : Normal (k := k) A) : IsStarNormal (bl A hA.1) := by
  constructor
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, tr_eq_star_bl]
  have hpL := proj_eq A hA.1 (v := toLp 2 (tl A hA.1 x, bl A hA.1 x))
    (u := toLp 2 (tl A hA.1 x, bl A hA.1 x)) (by
      have hm := proj_mem A hA.1 (toLp 2 (x,0))
      rwa [proj_l] at hm) (by simp)
  have hpR := proj_eq A hA.1 (v := toLp 2 (tr A hA.1 x, br A hA.1 x))
    (u := toLp 2 (tr A hA.1 x, br A hA.1 x)) (by
      have hm := proj_mem A hA.1 (toLp 2 (0,x))
      rwa [proj_r] at hm) (by simp)
  rw [proj_entries] at hpL hpR
  have hL : tl A hA.1 (tl A hA.1 x) + tr A hA.1 (bl A hA.1 x) = tl A hA.1 x :=
    congrArg (fun q : D H => q.ofLp.1) hpL
  have hR : bl A hA.1 (tr A hA.1 x) + br A hA.1 (br A hA.1 x) = br A hA.1 x :=
    congrArg (fun q : D H => q.ofLp.2) hpR
  simp only [br_eq_of_normal hA, map_sub] at hR
  calc
    tr A hA.1 (bl A hA.1 x) = tl A hA.1 x - tl A hA.1 (tl A hA.1 x) :=
      eq_sub_of_add_eq ((add_comm _ _).trans hL)
    _ = bl A hA.1 (tr A hA.1 x) := by
      rw [← sub_eq_zero]
      calc
        tl A hA.1 x - tl A hA.1 (tl A hA.1 x) - bl A hA.1 (tr A hA.1 x) =
          (x - tl A hA.1 x) - (bl A hA.1 (tr A hA.1 x) +
            (x - tl A hA.1 x - (tl A hA.1 x - tl A hA.1 (tl A hA.1 x)))) := by abel
        _ = 0 := by rw [hR, sub_self]

private theorem bounded_mul_graph (T S : End) :
    mul (boundedGraph T) (boundedGraph S) = boundedGraph (T * S) := by
  ext ⟨x,y⟩
  change (∃ z, z = S x ∧ y = T z) ↔ y = T (S x)
  simp

private theorem bounded_graph_injective :
    Function.Injective (boundedGraph : End → Relation H) := by
  intro T S h
  ext x : 1
  have hp : (x, T x) ∈ boundedGraph T := rfl
  rw [h] at hp
  exact hp

private def transformFamily {d : ℕ} (A : Fin d → Relation H)
    (hA : ∀ j, Normal (k := k) (A j)) : Fin d × Bool → End
  | (j,false) => tl (A j) (hA j).1
  | (j,true) => bl (A j) (hA j).1

private theorem transformFamily_normal {d : ℕ} (A : Fin d → Relation H)
    (hA : ∀ j, Normal (k := k) (A j)) (i : Fin d × Bool) :
    IsStarNormal (transformFamily A hA i) := by
  rcases i with ⟨j, b⟩
  cases b with
  | false => exact (show IsSelfAdjoint (tl (A j) (hA j).1) from tl_self _ _).isStarNormal
  | true => exact bl_normal (hA j)

private theorem transformFamily_real {d : ℕ} (A : Fin d → Relation H)
    (hA : ∀ j, SpectralAdmissible (k := k) (A j))
    (hk : ∀ z : k, star z = z) (i : Fin d × Bool) :
    IsSelfAdjoint (transformFamily A (fun j => (hA j).1) i) := by
  rcases i with ⟨j, b⟩
  cases b with
  | false => exact tl_self _ _
  | true => exact bl_self_of_self (hA j).1 ((hA j).2 hk).2.2

private theorem transformFamily_commute {d : ℕ} (A : Fin d → Relation H)
    (hA : ∀ j, Normal (k := k) (A j))
    (hcomm : ∀ i j, i ≠ j → StronglyCommute (k := k) (A i) (A j)) (i j : Fin d × Bool) :
    Commute (transformFamily A hA i) (transformFamily A hA j) := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  by_cases hij : i = j
  · subst j
    cases b <;> cases c
    · exact Commute.refl _
    · exact (bl_commutes_tl (hA i)).symm
    · exact bl_commutes_tl (hA i)
    · exact Commute.refl _
  · let G (m : Fin d) (a : Bool) : Relation H :=
      if a then transformS (k := k) (A m) else transformT (k := k) (A m)
    have hG (m : Fin d) (a : Bool) : G m a = boundedGraph (transformFamily A hA (m,a)) := by
      cases a
      · exact canonicalT_eq_tl _ _
      · exact canonicalS_eq_bl _ _
    have h := hcomm i j hij
    have hi : G i b ∈ [transformT (k := k) (A i), transformS (k := k) (A i),
        transformT (k := k) (A j), transformS (k := k) (A j)] := by cases b <;> simp [G]
    have hj : G j c ∈ [transformT (k := k) (A i), transformS (k := k) (A i),
        transformT (k := k) (A j), transformS (k := k) (A j)] := by cases c <;> simp [G]
    have he := h _ hi _ hj
    rw [hG, hG, bounded_mul_graph, bounded_mul_graph] at he
    exact bounded_graph_injective he

private theorem unique_full {d : ℕ} (F G : Symbol (Fin d → k) k → Relation H)
    (hF : Calculus F) (hG : Calculus G)
    (h : ∀ j : Fin d, F (fullCoordinate j) = G (fullCoordinate j)) : F = G := by
  let S : Set (Fin d → k) := Set.univ
  let e (x : Fin d → k) : S := ⟨x, Set.mem_univ _⟩
  have he : Measurable e := measurable_id.subtype_mk
  have heq := (calculus_coordinate_uniqueness S _ _
    (calculus_pushforward F hF e he) (calculus_pushforward G hG e he)).1 h
  funext f
  let g := compose f (Subtype.val : S → Fin d → k) measurable_subtype_coe
  have hfg : compose g e he = f := rfl
  simpa only [push, hfg] using congrFun heq g

section Recover

variable {X : Type*} [MeasurableSpace X]

private def nonzeroVersion (t : Symbol X k) : Symbol X k :=
  ⟨fun x => if t.val x = 0 then 1 else t.val x,
    Measurable.ite (t.property (measurableSet_singleton 0)) measurable_const t.property⟩

private theorem nonzeroVersion_ne_zero (t : Symbol X k) (x : X) :
    (nonzeroVersion t).val x ≠ 0 := by
  by_cases h : t.val x = 0 <;> simp [nonzeroVersion, h]

private theorem nonzeroVersion_eq_op (F : Symbol X k → Relation H) (hF : Calculus F)
    (t : Symbol X k) (ht : InjectiveOperator (F t)) : F (nonzeroVersion t) = F t := by
  have hn := calculus_null_characterizations F hF
  apply (hn.2.2.1 _ _).mpr
  have ht0 := (hn.2.2.2 t).mp ht
  have hset : {x | ¬ (nonzeroVersion t).val x = t.val x} = {x | ¬ t.val x ≠ 0} := by
    ext x
    by_cases hx : t.val x = 0 <;> simp [nonzeroVersion, hx]
  unfold Almost at ht0 ⊢
  rw [hset]
  exact ht0

private theorem recover_calculus {d : ℕ} (A : Fin d → Relation H) (hA : ∀ j, Normal (k := k) (A j))
    (F : Symbol X k → Relation H) (hF : Calculus F)
    (t s : Fin d → Symbol X k)
    (ht : ∀ j, F (t j) = boundedGraph (transformFamily A hA (j,false)))
    (hs : ∀ j, F (s j) = boundedGraph (transformFamily A hA (j,true))) :
    ∃ G : Symbol (Fin d → k) k → Relation H, Calculus G ∧ ∀ j, G (fullCoordinate j) = A j := by
  let p (x : X) (j : Fin d) := ((nonzeroVersion (t j)).val x)⁻¹ * (s j).val x
  have hp : Measurable p := measurable_pi_lambda _ (fun j => ((nonzeroVersion (t j)).property.inv).mul (s j).property)
  refine ⟨push F p hp, calculus_pushforward F hF p hp, ?_⟩
  intro j
  have hinj : InjectiveOperator (F (t j)) := by
    rw [ht j]
    intro x z y hx hz
    exact tl_injective (hA j) (hx.symm.trans hz)
  have ht' := nonzeroVersion_eq_op F hF (t j) hinj
  have hprops := calculus_first_properties F hF
  have hrec := (hprops.2.2.1 (nonzeroVersion (t j)) (nonzeroVersion_ne_zero (t j))).2
  have hbound : BoundedOperator (k := k) (F (s j)) := ⟨_, hs j⟩
  change F (times (reciprocal (nonzeroVersion (t j))) (s j)) = A j
  rw [← (hprops.2.1 _ _ hbound).2.1, ← hrec, ht', ht j, hs j]
  ext ⟨x,y⟩
  change (∃ v, v = bl (A j) (hA j).1 x ∧ v = tl (A j) (hA j).1 y) ↔ (x,y) ∈ A j
  rw [normal_graph_iff (hA j)]
  simpa using eq_comm (a := bl (A j) (hA j).1 x) (b := tl (A j) (hA j).1 y)

end Recover

end Graphs

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-! The continuous joint calculus is obtained by composing the inverse
Gelfand transform with pullback along the tuple of character evaluations. -/

section JointSpectrum

variable {B : Type*} [CStarAlgebra B] {ι : Type*} [Fintype ι]

private abbrev generated (T : ι → B) : StarSubalgebra ℂ B :=
  (StarAlgebra.adjoin ℂ (range T)).topologicalClosure

private theorem generated_commutative (T : ι → B) (hn : ∀ i, IsStarNormal (T i))
    (hc : ∀ i j, Commute (T i) (T j)) : IsMulCommutative (generated T) := by
  letI : IsMulCommutative (StarAlgebra.adjoin ℂ (range T)) :=
    StarAlgebra.isMulCommutative_adjoin ℂ (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact (hc i j).eq)
      (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact ((hn j).commute_star_right (hc i j)).eq)
  letI : CommRing (generated T) := StarSubalgebra.commRingTopologicalClosure _ mul_comm
  exact ⟨⟨mul_comm⟩⟩

private def generator (T : ι → B) (i : ι) : generated T :=
  ⟨T i, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨i,rfl⟩)⟩

variable (T : ι → B) [IsMulCommutative (generated T)]

private instance generatedClosed : IsClosed (generated T : Set B) := isClosed_closure

private instance generatedCStar : CommCStarAlgebra (generated T) where
  __ := StarSubalgebra.cstarAlgebra (generated T)
  mul_comm := mul_comm

private def jointEvaluation : C(characterSpace ℂ (generated T), ι → ℂ) :=
  ⟨fun χ i => χ (generator T i), continuous_pi (fun i => (gelfandStarTransform _ (generator T i)).continuous)⟩

private def jointSpectrum : Set (ι → ℂ) := range (jointEvaluation T)

private instance jointSpectrumCompact : CompactSpace (jointSpectrum T) :=
  isCompact_iff_compactSpace.mp (isCompact_range (jointEvaluation T).continuous)

private def jointChart : C(characterSpace ℂ (generated T), jointSpectrum T) :=
  ⟨fun χ => ⟨jointEvaluation T χ, ⟨χ,rfl⟩⟩, (jointEvaluation T).continuous.subtype_mk _⟩

private def chartHom {K X Y : Type*} [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(X,Y)) : C(Y,K) →⋆ₐ[K] C(X,K) where
  __ := ContinuousMap.compRightAlgHom K K e
  map_star' _ := rfl

private def jointHom : C(jointSpectrum T,ℂ) →⋆ₐ[ℂ] B :=
  (generated T).subtype.comp ((gelfandStarTransform (generated T)).symm.toStarAlgHom.comp
    (chartHom (jointChart T)))

private def jointCoordinate (i : ι) : C(jointSpectrum T, ℂ) :=
  ⟨fun z => z.val i, (continuous_apply i).comp continuous_subtype_val⟩

private theorem jointHom_coordinate (i : ι) : jointHom T (jointCoordinate T i) = T i := by
  change (↑((gelfandStarTransform (generated T)).symm
    (chartHom (jointChart T) (jointCoordinate T i))) : B) = T i
  have h : chartHom (jointChart T) (jointCoordinate T i) =
      gelfandStarTransform (generated T) (generator T i) := rfl
  rw [h, StarAlgEquiv.symm_apply_apply]
  rfl

end JointSpectrum

/-! Complexification on the Hilbert direct sum, with the original real
operator acting diagonally. -/

section Complexify

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev Complexified (E : Type*) := WithLp 2 (E × E)

private def complexStructure : Module.End ℝ (Complexified E) where
  toFun v := toLp 2 (-v.snd, v.fst)
  map_add' x y := by apply WithLp.ofLp_injective 2; simp [add_comm]
  map_smul' c x := by apply WithLp.ofLp_injective 2; simp

private theorem complexStructure_sq : complexStructure (E := E) * complexStructure = -1 := by
  ext x : 1
  apply WithLp.ofLp_injective 2
  change (-x.fst, -x.snd) = (-x.fst, -x.snd)
  simp

@[instance_reducible] private def complexifiedModule : Module ℂ (Complexified E) :=
  Module.compHom (Complexified E)
    (Complex.liftAux (complexStructure (E := E)) complexStructure_sq).toRingHom

attribute [local instance] complexifiedModule

private theorem complexified_smul (c : ℂ) (x : Complexified E) :
    (c • x).ofLp = (c.re • x.fst - c.im • x.snd, c.im • x.fst + c.re • x.snd) := by
  change (Complex.liftAux complexStructure complexStructure_sq c x).ofLp = _
  rw [Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]
  change (c.re • x.fst + c.im • -x.snd, c.re • x.snd + c.im • x.fst) = _
  simp [sub_eq_add_neg, add_comm]

private def complexifiedInner (x y : Complexified E) : ℂ :=
  ⟨inner ℝ x.fst y.fst + inner ℝ x.snd y.snd,
    inner ℝ x.fst y.snd - inner ℝ x.snd y.fst⟩

private theorem complexified_conj_symm (x y : Complexified E) :
    star (complexifiedInner y x) = complexifiedInner x y := by
  apply Complex.ext
  · exact congrArg₂ (· + ·) (real_inner_comm _ _) (real_inner_comm _ _)
  · change -(inner ℝ y.fst x.snd - inner ℝ y.snd x.fst) = _
    unfold complexifiedInner
    rw [real_inner_comm y.fst x.snd, real_inner_comm y.snd x.fst]
    ring

private theorem complexified_smul_inner (c : ℂ) (x y : Complexified E) :
    complexifiedInner (c • x) y = star c * complexifiedInner x y := by
  have hfst : (c • x).fst = c.re • x.fst - c.im • x.snd := congrArg Prod.fst (complexified_smul c x)
  have hsnd : (c • x).snd = c.im • x.fst + c.re • x.snd := congrArg Prod.snd (complexified_smul c x)
  apply Complex.ext <;>
    simp only [complexifiedInner, hfst, hsnd, inner_sub_left, inner_add_left, real_inner_smul_left,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] <;> ring

private theorem complexified_norm_sq (x : Complexified E) :
    ‖x‖ ^ 2 = (complexifiedInner x x).re := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [complexifiedInner]

@[instance_reducible] private def complexifiedNormedSpace : NormedSpace ℂ (Complexified E) where
  norm_smul_le c x := by
    have hright : complexifiedInner x (c • x) = c * complexifiedInner x x := by
      rw [← complexified_conj_symm (x := x) (y := c • x), complexified_smul_inner,
        star_mul, star_star, complexified_conj_symm, mul_comm]
    have h := complexified_smul_inner c x (c • x)
    rw [hright, ← mul_assoc, Complex.star_def, Complex.conj_mul'] at h
    rw [← Complex.ofReal_pow] at h
    have hs := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hs
    rw [← complexified_norm_sq, ← complexified_norm_sq, ← mul_pow] at hs
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs.le

@[instance_reducible] private def complexifiedIPS : InnerProductSpace ℂ (Complexified E) where
  toNormedSpace := complexifiedNormedSpace
  inner := complexifiedInner
  norm_sq_eq_re_inner := complexified_norm_sq
  conj_inner_symm := complexified_conj_symm
  add_left x y z := by
    apply Complex.ext <;> simp only [complexifiedInner, WithLp.add_fst, WithLp.add_snd,
      inner_add_left, Complex.add_re, Complex.add_im] <;> ring
  smul_left x y c := complexified_smul_inner c x y

attribute [local instance] complexifiedIPS

private def complexifyOperator (T : E →L[ℝ] E) : Complexified E →L[ℂ] Complexified E where
  toFun x := toLp 2 (T x.fst, T x.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    change (T (x.fst + y.fst), T (x.snd + y.snd)) = (T x.fst + T y.fst, T x.snd + T y.snd)
    simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    change (T (c • x).fst, T (c • x).snd) =
      (c • toLp 2 (T x.fst, T x.snd)).ofLp
    rw [complexified_smul]
    have h := complexified_smul c x
    rw [show (c • x).fst = c.re • x.fst - c.im • x.snd from congrArg Prod.fst h,
      show (c • x).snd = c.im • x.fst + c.re • x.snd from congrArg Prod.snd h]
    simp
  cont := (WithLp.prod_continuous_toLp 2 E E).comp
    ((T.continuous.comp (WithLp.prod_continuous_ofLp 2 E E).fst).prodMk
      (T.continuous.comp (WithLp.prod_continuous_ofLp 2 E E).snd))

private theorem complexifyOperator_apply (T : E →L[ℝ] E) (x : Complexified E) :
    complexifyOperator T x = toLp 2 (T x.fst, T x.snd) := rfl

variable [CompleteSpace E]

private theorem complexifyOperator_star (T : E →L[ℝ] E) :
    complexifyOperator (star T) = star (complexifyOperator T) := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  rw [star_eq_adjoint (complexifyOperator T), adjoint_inner_right]
  change complexifiedInner y (complexifyOperator (star T) x) =
    complexifiedInner (complexifyOperator T y) x
  apply Complex.ext <;> simp [complexifiedInner, complexifyOperator_apply,
    star_eq_adjoint, adjoint_inner_right]

private theorem complexifyOperator_norm (T : E →L[ℝ] E) : ‖complexifyOperator T‖ = ‖T‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
    apply add_le_add
    · simpa only [complexifyOperator_apply, WithLp.toLp_fst, ← mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x.fst) 2
    · simpa only [complexifyOperator_apply, WithLp.toLp_snd, ← mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x.snd) 2
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro x
    simpa [complexifyOperator_apply, WithLp.prod_norm_eq_of_L2] using
      (complexifyOperator T).le_opNorm (toLp 2 (x, 0))

private def complexifyHom : (E →L[ℝ] E) →⋆ₐ[ℝ] (Complexified E →L[ℂ] Complexified E) where
  toFun := complexifyOperator
  map_one' := by ext x : 1; rfl
  map_add' T S := by ext x : 1; rfl
  map_zero' := by ext x : 1; rfl
  map_mul' T S := by ext x : 1; rfl
  commutes' c := by
    ext x : 1
    simp only [Algebra.algebraMap_eq_smul_one, complexifyOperator_apply, smul_apply, one_apply_eq_self]
    change toLp 2 (c • x.fst, c • x.snd) = (c : ℂ) • x
    apply WithLp.ofLp_injective 2
    rw [complexified_smul]
    simp
  map_star' := complexifyOperator_star

private theorem complexifyHom_isometry : Isometry (complexifyHom (E := E)) :=
  AddMonoidHomClass.isometry_of_norm _ complexifyOperator_norm

end Complexify

section RealJointSpectrum

attribute [local instance] complexifiedModule complexifiedIPS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

private def realAsComplexHom {Z : Type*} [TopologicalSpace Z] : C(Z,ℝ) →⋆ₐ[ℝ] C(Z,ℂ) where
  __ := AlgHom.compLeftContinuous ℝ (RCLike.ofRealAm (K := ℂ)) Complex.continuous_ofReal
  map_star' f := by ext z; change (↑(star (f z)) : ℂ) = star (↑(f z) : ℂ); simp

private def realPartCoordinate {Z : Type*} [TopologicalSpace Z] (f : C(Z,ℂ)) : C(Z,ℝ) :=
  ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩

private theorem realAsComplex_realPart {Z : Type*} [TopologicalSpace Z] (f : C(Z,ℂ))
    (h : star f = f) : realAsComplexHom (realPartCoordinate f) = f := by
  ext z
  change ((f z).re : ℂ) = f z
  exact RCLike.conj_eq_iff_re.mp (congrArg (fun g : C(Z,ℂ) => g z) h)

private theorem jointHom_continuous (T : ι → Complexified E →L[ℂ] Complexified E)
    [IsMulCommutative (generated T)] : Continuous (jointHom T) := by
  have hiso : Isometry (gelfandStarTransform (generated T)) := gelfandTransform_isometry _
  let e : generated T ≃ᵢ C(characterSpace ℂ (generated T),ℂ) :=
    ⟨(gelfandStarTransform (generated T)).toEquiv, hiso⟩
  have hs := e.symm.continuous
  exact continuous_subtype_val.comp (hs.comp (ContinuousMap.continuous_precomp (jointChart T)))

private theorem real_joint_range (T : ι → E →L[ℝ] E) (hs : ∀ i, IsSelfAdjoint (T i))
    [IsMulCommutative (generated (fun i => complexifyHom (T i)))]
    (f : C(jointSpectrum (fun i => complexifyHom (T i)),ℝ)) :
    (jointHom (fun i => complexifyHom (T i))) (realAsComplexHom f) ∈ (complexifyHom (E := E)).range := by
  let U (i : ι) := complexifyHom (T i)
  let Z := jointSpectrum U
  let K : C(Z,ℝ) →⋆ₐ[ℝ] (Complexified E →L[ℂ] Complexified E) :=
    ((jointHom U).restrictScalars ℝ).comp realAsComplexHom
  let R := (complexifyHom (E := E)).range
  let S := R.comap K
  have hK : Continuous K := by
    change Continuous (jointHom U ∘ realAsComplexHom)
    apply (jointHom_continuous U).comp
    exact ContinuousMap.continuous_postcomp (X := Z) ⟨Complex.ofReal, Complex.continuous_ofReal⟩
  have hclosed : IsClosed (S : Set C(Z,ℝ)) :=
    (complexifyHom_isometry (E := E)).isClosedEmbedding.isClosed_range.preimage hK
  have hstar (i : ι) : star (jointCoordinate U i) = jointCoordinate U i := by
    ext ⟨z, χ, rfl⟩
    change star (χ (generator U i)) = χ (generator U i)
    rw [← map_star χ]
    congr 1
    apply Subtype.ext
    exact ((map_star complexifyHom (T i)).symm.trans (congrArg complexifyHom (hs i).star_eq))
  have hreal (i : ι) : realPartCoordinate (jointCoordinate U i) ∈ S := by
    change jointHom U (realAsComplexHom (realPartCoordinate (jointCoordinate U i))) ∈ R
    rw [realAsComplex_realPart _ (hstar i), jointHom_coordinate]
    exact ⟨T i, rfl⟩
  have hsep : S.SeparatesPoints := by
    intro x y hne
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    refine ⟨_, ⟨realPartCoordinate (jointCoordinate U i), hreal i, rfl⟩, ?_⟩
    intro he
    apply hi
    have h := realAsComplex_realPart _ (hstar i)
    exact (congrArg (fun (g : C(Z,ℂ)) => g x) h).symm.trans
      ((congrArg Complex.ofReal he).trans (congrArg (fun (g : C(Z,ℂ)) => g y) h))
  have hclosure := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  change f ∈ S
  have hf : f ∈ S.topologicalClosure := by rw [hclosure]; exact StarSubalgebra.mem_top
  exact (StarSubalgebra.topologicalClosure_minimal le_rfl hclosed) hf

set_option maxHeartbeats 1600000 in
private def realJointHom (T : ι → E →L[ℝ] E) (hs : ∀ i, IsSelfAdjoint (T i))
    [IsMulCommutative (generated (fun i => complexifyHom (T i)))] :
    C(jointSpectrum (fun i => complexifyHom (T i)),ℝ) →⋆ₐ[ℝ] (E →L[ℝ] E) :=
  ((StarAlgEquiv.ofInjective (complexifyHom (E := E)) (complexifyHom_isometry (E := E)).injective).symm.toStarAlgHom).comp
    ((((jointHom (fun i => complexifyHom (T i))).restrictScalars ℝ).comp realAsComplexHom).codRestrict
      _ (real_joint_range T hs))

set_option maxHeartbeats 1600000 in
private theorem realJointHom_coordinate (T : ι → E →L[ℝ] E) (hs : ∀ i, IsSelfAdjoint (T i))
    [IsMulCommutative (generated (fun i => complexifyHom (T i)))] (i : ι) :
    realJointHom T hs (realPartCoordinate (jointCoordinate (fun i => complexifyHom (T i)) i)) = T i := by
  let U (i : ι) := complexifyHom (T i)
  apply (complexifyHom_isometry (E := E)).injective
  have hstar : star (jointCoordinate U i) = jointCoordinate U i := by
    ext ⟨z, χ, rfl⟩
    change star (χ (generator U i)) = χ (generator U i)
    rw [← map_star χ]
    congr 1
    apply Subtype.ext
    exact ((map_star complexifyHom (T i)).symm.trans (congrArg complexifyHom (hs i).star_eq))
  let φ := StarAlgEquiv.ofInjective (complexifyHom (E := E)) complexifyHom_isometry.injective
  change (↑(φ (φ.symm ⟨jointHom U (realAsComplexHom (realPartCoordinate (jointCoordinate U i))), _⟩)) :
    Complexified E →L[ℂ] Complexified E) = U i
  rw [StarAlgEquiv.apply_symm_apply]
  exact (congrArg (jointHom U) (realAsComplex_realPart _ hstar)).trans (jointHom_coordinate U i)

end RealJointSpectrum

/-! Transport through the norm-preserving scalar field isomorphism supplied
by `RCLike`. -/

section ScalarTransfer

universe i

variable {k F H : Type*} [RCLike k] [RCLike F] [NormedAddCommGroup H]
  [InnerProductSpace k H] [CompleteSpace H]

private abbrev ScalarCopy (_ : F ≃+* k) (H : Type*) := H

variable (e : F ≃+* k)

@[instance_reducible] private def scalarCopyModule : Module F (ScalarCopy e H) :=
  Module.compHom H e.toRingHom

private theorem scalarCopy_smul (c : F) (x : ScalarCopy e H) :
    letI := scalarCopyModule (H := H) e
    c • x = (e c) • (x : H) := rfl

@[instance_reducible] private def scalarCopyIPS (hn : ∀ c : F, ‖e c‖ = ‖c‖)
    (hs : ∀ c : F, e (star c) = star (e c)) (hr : ∀ c : F, RCLike.re (e c) = RCLike.re c) :
    InnerProductSpace F (ScalarCopy e H) :=
  letI := scalarCopyModule (H := H) e
  { norm_smul_le := fun c x => (norm_smul_le (e c) (x : H)).trans_eq (by rw [hn c])
    inner := fun x y => e.symm (inner k (x : H) (y : H))
    norm_sq_eq_re_inner := fun x => by rw [← hr, e.apply_symm_apply]; exact InnerProductSpace.norm_sq_eq_re_inner _
    conj_inner_symm := fun x y => by
      apply e.injective
      change e (star (e.symm (inner k (y : H) (x : H)))) = e (e.symm (inner k (x : H) (y : H)))
      rw [hs, e.apply_symm_apply, e.apply_symm_apply]
      exact inner_conj_symm _ _
    add_left := fun x y z => by rw [inner_add_left, map_add]
    smul_left := fun x y c => by
      simp only [scalarCopy_smul, inner_smul_left, map_mul]
      change e.symm (star (e c)) * e.symm (inner k (x : H) (y : H)) = _
      rw [← hs, e.symm_apply_apply]
      rfl }

variable (hn : ∀ c : F, ‖e c‖ = ‖c‖) (hs : ∀ c : F, e (star c) = star (e c))
  (hr : ∀ c : F, RCLike.re (e c) = RCLike.re c)

local notation "E" => ScalarCopy e H
local notation "IP" => scalarCopyIPS (H := H) e hn hs hr

private def toScalarCopy (T : H →L[k] H) : letI := IP; E →L[F] E :=
  letI := IP
  { toFun := T
    map_add' := map_add T
    map_smul' := fun c x => map_smul T (e c) (x : H)
    cont := T.continuous }

private def fromScalarCopy : letI := IP; (E →L[F] E) → H →L[k] H :=
  letI := IP
  fun T =>
  { toFun := T
    map_add' := map_add T
    map_smul' := fun c x => by
      obtain ⟨a,rfl⟩ := e.surjective c
      exact map_smul T a (x : E)
    cont := T.continuous }

include hn hs hr in
private theorem toScalarCopy_star (T : H →L[k] H) :
    letI := IP
    toScalarCopy e hn hs hr (star T) = star (toScalarCopy e hn hs hr T) := by
  letI := IP
  ext x : 1
  apply ext_inner_left F
  intro y
  rw [star_eq_adjoint (toScalarCopy e hn hs hr T), adjoint_inner_right]
  change e.symm (inner k (y : H) (star T x)) = e.symm (inner k (T y) (x : H))
  rw [star_eq_adjoint, adjoint_inner_right]

include hn hs hr in
private theorem fromScalarCopy_star :
    letI := IP
    ∀ T : E →L[F] E, fromScalarCopy e hn hs hr (star T) = star (fromScalarCopy e hn hs hr T) := by
  letI := IP
  intro T
  ext x : 1
  have h := DFunLike.congr_fun (toScalarCopy_star e hn hs hr (fromScalarCopy e hn hs hr T)) x
  exact h.symm

variable {X : Type*} [TopologicalSpace X]

private def scalarCopyFunction (f : C(X,k)) : C(X,F) :=
  ⟨e.symm ∘ f, (AddMonoidHomClass.isometry_of_norm e.symm
    (fun c => by simpa using (hn (e.symm c)).symm)).continuous.comp f.continuous⟩

private def fromScalarCopyHom : letI := IP;
    (C(X,F) →⋆ₐ[F] (E →L[F] E)) → C(X,k) →⋆ₐ[k] (H →L[k] H) :=
  letI := IP
  fun L =>
  { toFun f := fromScalarCopy e hn hs hr (L (scalarCopyFunction e hn f))
    map_zero' := by
      have h : scalarCopyFunction e hn (0 : C(X,k)) = 0 := by ext x; exact map_zero e.symm
      rw [h, map_zero]; rfl
    map_one' := by
      have h : scalarCopyFunction e hn (1 : C(X,k)) = 1 := by ext x; exact map_one e.symm
      rw [h, map_one]; rfl
    map_add' f g := by
      have h : scalarCopyFunction e hn (f + g) = scalarCopyFunction e hn f + scalarCopyFunction e hn g := by
        ext x; exact map_add e.symm _ _
      rw [h, map_add]; rfl
    map_mul' f g := by
      have h : scalarCopyFunction e hn (f * g) = scalarCopyFunction e hn f * scalarCopyFunction e hn g := by
        ext x; exact map_mul e.symm _ _
      rw [h, map_mul]; rfl
    commutes' c := by
      have h : scalarCopyFunction e hn (algebraMap k C(X,k) c) = algebraMap F C(X,F) (e.symm c) := rfl
      rw [h, AlgHomClass.commutes]
      ext x : 1
      change (e (e.symm c)) • (x : H) = c • (x : H)
      rw [e.apply_symm_apply]
    map_star' f := by
      have h : scalarCopyFunction e hn (star f) = star (scalarCopyFunction e hn f) := by
        ext x
        change e.symm (star (f x)) = star (e.symm (f x))
        apply e.injective
        rw [hs, e.apply_symm_apply, e.apply_symm_apply]
      rw [h, map_star, fromScalarCopy_star] }

private def scalarRestoreFunction (f : C(X,F)) : C(X,k) :=
  ⟨e ∘ f, (AddMonoidHomClass.isometry_of_norm e hn).continuous.comp f.continuous⟩

private def BoundedJoint {ι : Type i} (T : ι → H →L[k] H) : Prop :=
  ∃ (X : Type i) (m : MetricSpace X), letI := m
    ∃ hm : CompactSpace X, letI := hm
      ∃ (L : C(X,k) →⋆ₐ[k] (H →L[k] H)) (f : ι → C(X,k)), ∀ i, L (f i) = T i

private theorem boundedJoint_transfer {ι : Type i} (T : ι → H →L[k] H) :
    (letI := IP; BoundedJoint (toScalarCopy e hn hs hr ∘ T)) → BoundedJoint T := by
  letI := IP
  rintro ⟨X,m,hc,L,f,hf⟩
  letI := m
  letI := hc
  refine ⟨X,m,hc,fromScalarCopyHom e hn hs hr L,scalarRestoreFunction e hn ∘ f,?_⟩
  intro i
  change fromScalarCopy e hn hs hr (L (scalarCopyFunction e hn (scalarRestoreFunction e hn (f i)))) = T i
  have h : scalarCopyFunction e hn (scalarRestoreFunction e hn (f i)) = f i := by
    ext x; exact e.symm_apply_apply _
  rw [h, hf i]
  rfl

end ScalarTransfer

/-! Algebraic regularization extends a bounded, sequentially continuous
representation to closed graphs of arbitrary finite Borel symbols. -/

section BorelExtension

variable {k : Type*} [RCLike k]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]
variable {X : Type*} [MeasurableSpace X]

local notation "End" => H →L[k] H

set_option linter.unusedSectionVars false

private theorem addBound {f g : Symbol X k} (hf : BoundedSymbol f) (hg : BoundedSymbol g) : BoundedSymbol (plus f g) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  exact ⟨A+B, fun x => (norm_add_le _ _).trans (add_le_add (hA x) (hB x))⟩

private theorem mulBound {f g : Symbol X k} (hf : BoundedSymbol f) (hg : BoundedSymbol g) : BoundedSymbol (times f g) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨max A 0 * max B 0,fun x => ?_⟩
  change ‖f.val x * g.val x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ((hA x).trans (le_max_left _ _)) ((hB x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private theorem constBound (c : k) : BoundedSymbol (constant (X := X) c) := ⟨‖c‖,fun _ => le_rfl⟩

private theorem scalarBound (c : k) {f : Symbol X k} (hf : BoundedSymbol f) : BoundedSymbol (scalar c f) :=
  mulBound (constBound c) hf

private theorem starBound {f : Symbol X k} (hf : BoundedSymbol f) : BoundedSymbol (starSymbol f) := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C,fun x => by change ‖star (f.val x)‖ ≤ C; simpa using hC x⟩

private theorem indBound (C : Set X) (hC : MeasurableSet C) : BoundedSymbol (indicator C hC : Symbol X k) := by
  refine ⟨1,fun x => ?_⟩
  by_cases hx : x ∈ C <;> simp [indicator,hx]

private theorem regApply (f : Symbol X k) (x : X) : (regularizer f).val x =
    (RCLike.ofReal (1 + ‖f.val x‖))⁻¹ := rfl

private theorem regNe (f : Symbol X k) (x : X) : (regularizer f).val x ≠ 0 := by
  rw [regApply]
  apply inv_ne_zero
  rw [RCLike.ofReal_ne_zero]
  positivity

private theorem regBound (f : Symbol X k) : BoundedSymbol (regularizer f) := by
  refine ⟨1,fun x => ?_⟩
  rw [regApply, norm_inv, RCLike.norm_ofReal, abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
  linarith [norm_nonneg (f.val x)]

private theorem regTimesBound (f : Symbol X k) : BoundedSymbol (times (regularizer f) f) := by
  refine ⟨1,fun x => ?_⟩
  change ‖(regularizer f).val x * f.val x‖ ≤ 1
  rw [regApply, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (by positivity), mul_comm, ← div_eq_mul_inv,
    div_le_one (by positivity)]
  linarith

private theorem symbol_ext {f g : Symbol X k} (h : ∀ x, f.val x = g.val x) : f = g := Subtype.ext (funext h)

private theorem tmAssoc (f g h : Symbol X k) : times (times f g) h = times f (times g h) :=
  symbol_ext (fun _ => mul_assoc _ _ _)

private theorem tmComm (f g : Symbol X k) : times f g = times g f := symbol_ext (fun _ => mul_comm _ _)

private def rep (L : BoundedSymbols X k → End) (f : Symbol X k) (hf : BoundedSymbol f) : End := L ⟨f,hf⟩

private theorem rep_mul (L : BoundedSymbols X k → End) (hL : BoundedHom L)
    {f g : Symbol X k} (hf : BoundedSymbol f) (hg : BoundedSymbol g) (h : BoundedSymbol (times f g)) (x : H) :
    rep L (times f g) h x = rep L f hf (rep L g hg x) := by
  exact DFunLike.congr_fun (hL.2.2.1 f g hf hg (addBound hf hg) h).2 x

private theorem rep_congr (L : BoundedSymbols X k → End) {f g : Symbol X k} (h : f = g)
    (hf : BoundedSymbol f) (hg : BoundedSymbol g) (x : H) : rep L f hf x = rep L g hg x := by cases h; rfl

private theorem rep_injective (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L)
    (r : Symbol X k) (hr : BoundedSymbol r) (hn : ∀ x, r.val x ≠ 0) : Function.Injective (rep L r hr) := by
  let cuts (n : ℕ) : Set X := {x | ‖(r.val x)⁻¹‖ ≤ (n : ℝ)}
  have hm (n : ℕ) : MeasurableSet (cuts n) := measurableSet_le r.property.inv.norm measurable_const
  let e (n : ℕ) : Symbol X k := indicator (cuts n) (hm n)
  let s (n : ℕ) : Symbol X k := ⟨(cuts n).indicator (fun x => (r.val x)⁻¹), r.property.inv.indicator (hm n)⟩
  have hs (n : ℕ) : BoundedSymbol (s n) := by
    refine ⟨n,fun x => ?_⟩
    by_cases hx : x ∈ cuts n
    · change ‖(r.val x)⁻¹‖ ≤ (n : ℝ) at hx
      have hx' : x ∈ cuts n := hx
      simpa [s,hx'] using hx
    · simp [s,hx]
  have he (n : ℕ) : BoundedSymbol (e n) := indBound _ _
  have hEq (n : ℕ) : times (s n) r = e n := by
    apply symbol_ext
    intro x
    by_cases hx : x ∈ cuts n
    · simp [times,s,e,indicator,hx,hn x]
    · simp [times,s,e,indicator,hx]
  have hpt : Pointwise e (constant 1) := by
    intro x
    obtain ⟨N,hN⟩ := exists_nat_ge ‖(r.val x)⁻¹‖
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn'
    have hx : x ∈ cuts n := hN.trans (Nat.cast_le.mpr hn')
    simp [e,indicator,constant,hx]
  have h (x : H) (hx : rep L r hr x = 0) : x = 0 := by
    have hlim := hbp e (constant 1) he (constBound 1) ⟨hpt,1,fun n => by
      intro a
      by_cases ha : a ∈ cuts n <;> simp [e,indicator,ha]⟩ x x
    have he' (n : ℕ) : rep L (e n) (he n) x = 0 := by
      rw [← rep_congr L (hEq n) (mulBound (hs n) hr) (he n) x, rep_mul L hL (hs n) hr, hx, map_zero]
    change Tendsto (fun n => inner k x (rep L (e n) (he n) x)) atTop
      (𝓝 (inner k x (rep L (constant 1) (constBound 1) x))) at hlim
    simp only [he', inner_zero_right] at hlim
    unfold rep at hlim
    rw [hL.2.1, one_smul] at hlim
    change Tendsto (fun _ : ℕ => (0 : k)) atTop (𝓝 (inner k x x)) at hlim
    exact (inner_self_eq_zero (𝕜 := k)).mp (tendsto_nhds_unique hlim tendsto_const_nhds)
  intro x y hxy
  exact sub_eq_zero.mp (h _ (by rw [map_sub,hxy,sub_self]))

private def extended (L : BoundedSymbols X k → End) (f : Symbol X k) : Relation H :=
  {p | rep L (times (regularizer f) f) (regTimesBound f) p.1 = rep L (regularizer f) (regBound f) p.2}

private theorem extended_as_graph (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L)
    (f t : Symbol X k) (ht : BoundedSymbol t) (htf : BoundedSymbol (times t f))
    (x y : H) (hv : ∀ a, t.val a ≠ 0) :
    (x,y) ∈ extended L f ↔ rep L (times t f) htf x = rep L t ht y := by
  let r := regularizer f
  have hr : BoundedSymbol r := regBound f
  have hrf : BoundedSymbol (times r f) := regTimesBound f
  have hre : Function.Injective (rep L r hr) := rep_injective L hL hbp r hr (regNe f)
  have hte : Function.Injective (rep L t ht) := rep_injective L hL hbp t ht hv
  have hm (x : H) :
      rep L r hr (rep L (times t f) htf x) = rep L t ht (rep L (times r f) hrf x) := by
    rw [← rep_mul L hL hr htf (mulBound hr htf) x, ← rep_mul L hL ht hrf (mulBound ht hrf) x]
    exact rep_congr L (symbol_ext (fun _ => mul_left_comm _ _ _)) _ _ x
  have hc (y : H) : rep L r hr (rep L t ht y) = rep L t ht (rep L r hr y) := by
    rw [← rep_mul L hL hr ht (mulBound hr ht) y, ← rep_mul L hL ht hr (mulBound ht hr) y]
    exact rep_congr L (tmComm r t) _ _ y
  change rep L (times r f) hrf x = rep L r hr y ↔ _
  constructor
  · intro h
    apply hre
    rw [hm,h,hc]
  · intro h
    apply hte
    rw [← hm,h,hc]

private theorem extended_calibration (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L)
    (f : Symbol X k) (hf : BoundedSymbol f) : extended L f = boundedGraph (rep L f hf) := by
  have h : times (constant 1 : Symbol X k) f = f := symbol_ext (fun _ => one_mul _)
  ext ⟨x,y⟩
  rw [extended_as_graph L hL hbp f (constant 1) (constBound 1) (mulBound (constBound 1) hf) x y (fun _ => one_ne_zero)]
  rw [rep_congr L h _ hf x]
  change rep L f hf x = L ⟨constant 1, constBound 1⟩ y ↔ y = rep L f hf x
  rw [hL.2.1, one_smul]
  exact eq_comm

private theorem closed_extended (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L)
    (f : Symbol X k) : ClosedOperator (k := k) (extended L f) := by
  let R := rep L (regularizer f) (regBound f)
  let S := rep L (times (regularizer f) f) (regTimesBound f)
  have hR : Function.Injective R := rep_injective L hL hbp _ _ (regNe f)
  refine ⟨inferInstance, isClosed_eq (S.continuous.comp continuous_fst) (R.continuous.comp continuous_snd), ?_, ?_, ?_, ?_⟩
  · change S 0 = R 0
    simp
  · intro x y u v h1 h2
    change S x = R y at h1
    change S u = R v at h2
    change S (x + u) = R (y + v)
    rw [map_add, map_add, h1, h2]
  · intro c x y h
    change S x = R y at h
    change S (c • x) = R (c • y)
    rw [map_smul, map_smul, h]
  · intro x y z h1 h2
    exact hR (h1.symm.trans h2)

private theorem common_bounds (f g : Symbol X k) :
    let r := times (regularizer f) (regularizer g)
    (∀ a, r.val a ≠ 0) ∧ BoundedSymbol r ∧ BoundedSymbol (times r f) ∧
      BoundedSymbol (times r g) ∧ BoundedSymbol (times r (times f g)) := by
  dsimp only
  refine ⟨fun a => mul_ne_zero (regNe f a) (regNe g a), mulBound (regBound f) (regBound g), ?_, ?_, ?_⟩
  · rw [tmComm (regularizer f), tmAssoc]
    exact mulBound (regBound g) (regTimesBound f)
  · rw [tmAssoc]
    exact mulBound (regBound f) (regTimesBound g)
  · rw [show times (times (regularizer f) (regularizer g)) (times f g) =
          times (times (regularizer f) f) (times (regularizer g) g) from
      symbol_ext (fun x => by change ((_ : k) * _) * (_ * _) = (_ * _) * (_ * _); ac_rfl)]
    exact mulBound (regTimesBound f) (regTimesBound g)

private theorem extended_add (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L)
    (f g : Symbol X k) : add (extended L f) (extended L g) ⊆ extended L (plus f g) := by
  let r := times (regularizer f) (regularizer g)
  obtain ⟨hn,hr,hf,hg,_⟩ := common_bounds f g
  have hd : times r (plus f g) = plus (times r f) (times r g) := symbol_ext (fun _ => mul_add _ _ _)
  have hsum : BoundedSymbol (times r (plus f g)) := hd.symm ▸ addBound hf hg
  rintro ⟨x,z⟩ ⟨u,v,hu,hv,he⟩
  change z = u + v at he
  subst z
  have hu' := (extended_as_graph L hL hbp f r hr hf x u hn).mp hu
  have hv' := (extended_as_graph L hL hbp g r hr hg x v hn).mp hv
  apply (extended_as_graph L hL hbp _ r hr hsum x (u+v) hn).mpr
  rw [rep_congr L hd hsum (addBound hf hg) x, map_add, ← hu', ← hv']
  exact DFunLike.congr_fun (hL.2.2.1 _ _ hf hg (addBound hf hg) (mulBound hf hg)).1 x

private theorem extended_scale (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L)
    (c : k) (f : Symbol X k) : scale c (extended L f) ⊆ extended L (scalar c f) := by
  let r := regularizer f
  have h : times r (scalar c f) = scalar c (times r f) := symbol_ext (fun _ => mul_left_comm _ _ _)
  have hb := scalarBound c (regTimesBound f)
  have hb' : BoundedSymbol (times r (scalar c f)) := h.symm ▸ hb
  rintro ⟨x,y⟩ ⟨u,hu,he⟩
  change y = c • u at he
  subst y
  have hu' := (extended_as_graph L hL hbp f r (regBound f) (regTimesBound f) x u (regNe f)).mp hu
  apply (extended_as_graph L hL hbp _ r (regBound f) hb' x (c • u) (regNe f)).mpr
  rw [rep_congr L h hb' hb x, map_smul, ← hu']
  change rep L (times (constant c) (times r f)) hb x = _
  rw [rep_mul L hL (constBound c) (regTimesBound f) hb]
  unfold rep
  rw [hL.2.1]
  rfl

private theorem extended_mul_iff (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L)
    (f g : Symbol X k) (x y z : H) (hy : (x,y) ∈ extended L g) :
    (y,z) ∈ extended L f ↔ (x,z) ∈ extended L (times f g) := by
  let r := times (regularizer f) (regularizer g)
  obtain ⟨hn,hr,hf,hg,hfg⟩ := common_bounds f g
  let q := times r f
  have hq : BoundedSymbol q := hf
  have hqg : BoundedSymbol (times q g) := (tmAssoc r f g).symm ▸ hfg
  -- Use an everywhere-nonzero multiplier for the output equation for `g`.
  -- The multiplier `q = rf` can vanish, so multiply the equation by the regularizer of `g` first.
  let e := regularizer g
  have hleft : rep L e (regBound g) (rep L (times q g) hqg x) =
      rep L q hq (rep L (times e g) (regTimesBound g) x) := by
    rw [← rep_mul L hL (regBound g) hqg (mulBound (regBound g) hqg) x,
      ← rep_mul L hL hq (regTimesBound g) (mulBound hq (regTimesBound g)) x]
    exact rep_congr L (symbol_ext (fun _ => mul_left_comm _ _ _)) _ _ x
  have hright : rep L e (regBound g) (rep L q hq y) = rep L q hq (rep L e (regBound g) y) := by
    rw [← rep_mul L hL (regBound g) hq (mulBound (regBound g) hq) y,
      ← rep_mul L hL hq (regBound g) (mulBound hq (regBound g)) y]
    exact rep_congr L (tmComm e q) _ _ y
  have hrel : rep L (times r (times f g)) hfg x = rep L q hq y := by
    rw [← rep_congr L (tmAssoc r f g) hqg hfg x]
    apply rep_injective L hL hbp e (regBound g) (regNe g)
    change rep L (times e g) (regTimesBound g) x = rep L e (regBound g) y at hy
    rw [hleft,hright,hy]
  rw [extended_as_graph L hL hbp f r hr hf y z hn, extended_as_graph L hL hbp _ r hr hfg x z hn, hrel]

private theorem be_value (T : End) (x : H) : value (boundedGraph T) x = T x := by
  rw [value, dif_pos (show ∃ y, (x,y) ∈ boundedGraph T from ⟨T x,rfl⟩)]
  exact Classical.choose_spec (show ∃ y, (x,y) ∈ boundedGraph T from ⟨T x,rfl⟩)

private theorem extended_calculus (L : BoundedSymbols X k → End) (hL : BoundedHom L) (hbp : BoundedWeakBP L) :
    Calculus (extended L) := by
  have hbound (f : Symbol X k) (hf : BoundedSymbol f) := extended_calibration L hL hbp f hf
  refine ⟨closed_extended L hL hbp, ⟨?_, extended_add L hL hbp, extended_scale L hL hbp, ?_, ?_⟩, ?_, ?_⟩
  · rw [hbound _ (constBound 1)]
    unfold rep
    rw [hL.2.1, one_smul]
    rfl
  · rintro f g ⟨x,z⟩ ⟨y,hy,hz⟩
    exact (extended_mul_iff L hL hbp f g x y z hy).mp hz
  · intro f g
    ext x
    constructor
    · rintro ⟨z, y,hy,hz⟩
      exact ⟨⟨y,hy⟩,⟨z,(extended_mul_iff L hL hbp f g x y z hy).mp hz⟩⟩
    · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
      exact ⟨z,y,hy,(extended_mul_iff L hL hbp f g x y z hy).mpr hz⟩
  · intro f hf
    have hs := starBound hf
    rw [hbound f hf, hbound (starSymbol f) hs]
    exact ⟨⟨_,rfl⟩,(hL.2.2.2 f hf hs).symm⟩
  · intro fs f hp
    have hfs (n : ℕ) : BoundedSymbol (fs n) := ⟨hp.2.choose, hp.2.choose_spec n⟩
    have hf : BoundedSymbol f := ⟨hp.2.choose,fun x => le_of_tendsto' (hp.1 x).norm (fun n => hp.2.choose_spec n x)⟩
    refine ⟨fun n => ⟨_,hbound _ (hfs n)⟩,⟨_,hbound _ hf⟩,fun x y => ?_⟩
    simpa only [hbound _ (hfs _), hbound _ hf, be_value, rep] using hbp fs f hfs hf hp x y

end BorelExtension

/-! A scalar Riesz measure for each vector implements extension from
continuous functions to bounded Borel functions by density in `L²`. -/

section ContinuousExtension

variable {k : Type*} [RCLike k]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

local notation "End" => H →L[k] H

private def scalarAction (L : C(X,k) →⋆ₐ[k] End) (x : H) : C(X,k) →ₗ[k] H where
  toFun f := L f x
  map_add' f g := by simp
  map_smul' c f := by simp

private def realAsScalar (f : C(X,ℝ)) : C(X,k) := ⟨fun z => (f z : k), RCLike.continuous_ofReal.comp f.continuous⟩

private def vectorFunctional (L : C(X,k) →⋆ₐ[k] End) (x : H) : C_c(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := RCLike.re (inner k x (L (realAsScalar f.toContinuousMap) x))
  map_add' f g := by
    have h : realAsScalar (k := k) ((f + g).toContinuousMap) = realAsScalar f.toContinuousMap + realAsScalar g.toContinuousMap := by
      ext z; exact RCLike.ofReal_add _ _
    simp only [h, map_add, add_apply, inner_add_right]
  map_smul' c f := by
    have h : realAsScalar (k := k) ((c • f).toContinuousMap) = (c : k) • realAsScalar f.toContinuousMap := by
      ext z; exact RCLike.ofReal_mul _ _
    simp only [h, map_smul, smul_apply, inner_smul_right, RCLike.re_ofReal_mul]
    rfl

private theorem norm_sq_eval (L : C(X,k) →⋆ₐ[k] End) (x : H) (f : C(X,k)) :
    ‖L f x‖ ^ 2 = RCLike.re (inner k x (L (star f * f) x)) := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private def positiveVectorFunctional (L : C(X,k) →⋆ₐ[k] End) (x : H) : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (vectorFunctional L x) (fun f hf => by
    let g : C(X,k) := ⟨fun z => (Real.sqrt (f z) : k), by fun_prop⟩
    have he : realAsScalar f.toContinuousMap = star g * g := by
      ext z
      change (f z : k) = star (↑(Real.sqrt (f z)) : k) * ↑(Real.sqrt (f z))
      rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← sq, Real.sq_sqrt (hf z)]
    change 0 ≤ RCLike.re (inner k x (L (realAsScalar f.toContinuousMap) x))
    rw [he, ← norm_sq_eval]; positivity)

private def vectorMeasure (L : C(X,k) →⋆ₐ[k] End) (x : H) : Measure X :=
  RealRMK.rieszMeasure (positiveVectorFunctional L x)

private instance vectorMeasure_finite (L : C(X,k) →⋆ₐ[k] End) (x : H) : IsFiniteMeasure (vectorMeasure L x) :=
  RealRMK.instIsFiniteMeasureRieszMeasure _

private instance vectorMeasure_regular (L : C(X,k) →⋆ₐ[k] End) (x : H) : (vectorMeasure L x).Regular :=
  RealRMK.regular_rieszMeasure _

private theorem vectorMeasure_integral (L : C(X,k) →⋆ₐ[k] End) (x : H) (f : C(X,ℝ)) :
    (∫ z, f z ∂(vectorMeasure L x)) = RCLike.re (inner k x (L (realAsScalar f) x)) :=
  RealRMK.integral_rieszMeasure (positiveVectorFunctional L x) (CompactlySupportedContinuousMap.continuousMapEquiv f)

private theorem vectorMeasure_mass (L : C(X,k) →⋆ₐ[k] End) (x : H) :
    (vectorMeasure L x Set.univ).toReal = ‖x‖ ^ 2 := by
  have h := vectorMeasure_integral L x (1 : C(X,ℝ))
  have he : realAsScalar (1 : C(X,ℝ)) = (1 : C(X,k)) := by ext z; simp [realAsScalar]
  change (∫ _ : X, (1 : ℝ) ∂vectorMeasure L x) = _ at h
  rw [integral_const, smul_eq_mul, mul_one, he, map_one, one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
  exact h

private theorem scalarAction_norm (L : C(X,k) →⋆ₐ[k] End) (x : H) (f : C(X,k)) :
    ‖L f x‖ = ‖ContinuousMap.toLp 2 (vectorMeasure L x) k f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eval]
  let g : C(X,ℝ) := ⟨fun z => ‖f z‖ ^ 2, by fun_prop⟩
  have hg : realAsScalar g = star f * f := by
    ext z
    change RCLike.ofReal (‖f z‖ ^ 2) = (starRingEnd k) (f z) * f z
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  rw [← hg, ← vectorMeasure_integral]
  have he := ContinuousMap.inner_toLp (μ := vectorMeasure L x) f f
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at he
  have hi : (∫ z, f z * (starRingEnd k) (f z) ∂vectorMeasure L x) =
      RCLike.ofReal (∫ z, g z ∂vectorMeasure L x) := by
    have hgint : Integrable g (vectorMeasure L x) :=
      memLp_one_iff_integrable.mp (g.memLp (p := 1) _ ℝ)
    change _ = (RCLike.ofRealCLM : ℝ →L[ℝ] k) (∫ z, g z ∂vectorMeasure L x)
    rw [← (RCLike.ofRealCLM : ℝ →L[ℝ] k).integral_comp_comm hgint]
    congr 1
    funext z
    change f z * (starRingEnd k) (f z) = RCLike.ofReal (‖f z‖ ^ 2)
    rw [RCLike.mul_conj, RCLike.ofReal_pow]
  exact RCLike.ofReal_injective (hi.symm.trans he.symm)

private def vmap (L : C(X,k) →⋆ₐ[k] End) (x : H) : Lp k 2 (vectorMeasure L x) →L[k] H :=
  (scalarAction L x).extendOfNorm (ContinuousMap.toLp 2 (vectorMeasure L x) k).toLinearMap

set_option maxHeartbeats 600000 in
private theorem vmap_eval (L : C(X,k) →⋆ₐ[k] End) (x : H) (f : C(X,k)) :
    vmap L x (ContinuousMap.toLp 2 (vectorMeasure L x) k f) = L f x := by
  let e : C(X,k) →ₗ[k] Lp k 2 (vectorMeasure L x) := (ContinuousMap.toLp 2 (vectorMeasure L x) k).toLinearMap
  let a := scalarAction L x
  have he : DenseRange e := ContinuousMap.toLp_denseRange k _ k (by norm_num)
  have ha : ∃ C : ℝ, ∀ g, ‖a g‖ ≤ C * ‖e g‖ := ⟨1, fun g => by
    change ‖L g x‖ ≤ 1 * ‖ContinuousMap.toLp 2 (vectorMeasure L x) k g‖
    rw [one_mul, scalarAction_norm]⟩
  exact LinearMap.extendOfNorm_eq (f := a) (e := e) he ha f

private theorem vmap_isometry (L : C(X,k) →⋆ₐ[k] End) (x : H) : Isometry (vmap L x) := by
  apply AddMonoidHomClass.isometry_of_norm
  have hd := ContinuousMap.toLp_denseRange k (vectorMeasure L x) k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have h := hd.equalizer (continuous_norm.comp (vmap L x).continuous) continuous_norm (by
    funext f
    change ‖vmap L x (ContinuousMap.toLp 2 (vectorMeasure L x) k f)‖ = _
    exact scalarAction_norm L x f |> fun hh => (congrArg norm (vmap_eval L x f)).trans hh)
  exact congrFun h

private theorem memLp_of_bound (μ : Measure X) [IsFiniteMeasure μ] (f : Symbol X k)
    (hf : BoundedSymbol f) : MemLp f.val 2 μ := by
  obtain ⟨C,hC⟩ := hf
  exact MemLp.of_bound f.property.aestronglyMeasurable C (ae_of_all _ hC)

private def borelApply (L : C(X,k) →⋆ₐ[k] End) (f : Symbol X k) (hf : BoundedSymbol f) (x : H) : H :=
  vmap L x ((memLp_of_bound (vectorMeasure L x) f hf).toLp f.val)

private theorem borel_continuous (L : C(X,k) →⋆ₐ[k] End) (f : C(X,k)) (x : H)
    (hf : BoundedSymbol (continuousSymbol f)) : borelApply L (continuousSymbol f) hf x = L f x :=
  vmap_eval L x f

private theorem approx_in_eLpNorm (μ : Measure X) [IsFiniteMeasure μ] (f : Symbol X k)
    (hf : BoundedSymbol f) : ∃ fs : ℕ → C(X,k),
    Tendsto (fun n => eLpNorm (⇑(fs n) - f.val) 2 μ) atTop (𝓝 0) := by
  have hd := ContinuousMap.toLp_denseRange k μ k (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨us,hus,hl⟩ := mem_closure_iff_seq_limit.mp (hd ((memLp_of_bound μ f hf).toLp f.val))
  choose fs hfs using hus
  refine ⟨fs, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (fs n).memLp μ k)
    f.val (memLp_of_bound μ f hf)).mp ?_⟩
  convert hl using 1
  funext n
  exact hfs n

private theorem tendsto_eval (L : C(X,k) →⋆ₐ[k] End) (x : H) (μ : Measure X)
    (hμ : vectorMeasure L x ≤ μ) (fs : ℕ → Symbol X k) (f : Symbol X k)
    (hfs : ∀ n, BoundedSymbol (fs n)) (hf : BoundedSymbol f)
    (h : Tendsto (fun n => eLpNorm ((fs n).val - f.val) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => borelApply L (fs n) (hfs n) x) atTop (𝓝 (borelApply L f hf x)) := by
  apply (vmap L x).continuous.continuousAt.tendsto.comp
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (μ := vectorMeasure L x) _ _ _ _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun n => eLpNorm_mono_measure _ hμ)

private theorem continuous_bounded (f : C(X,k)) : BoundedSymbol (continuousSymbol f) :=
  ⟨‖f‖, f.norm_coe_le_norm⟩

private theorem tendsto_eval_continuous (L : C(X,k) →⋆ₐ[k] End) (x : H) (μ : Measure X)
    (hμ : vectorMeasure L x ≤ μ) (fs : ℕ → C(X,k)) (f : Symbol X k) (hf : BoundedSymbol f)
    (h : Tendsto (fun n => eLpNorm (⇑(fs n) - f.val) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => L (fs n) x) atTop (𝓝 (borelApply L f hf x)) := by
  simpa only [borel_continuous] using tendsto_eval L x μ hμ (fun n => continuousSymbol (fs n)) f
    (fun n => continuous_bounded (fs n)) hf h

set_option maxHeartbeats 600000 in
private def borelLinear (L : C(X,k) →⋆ₐ[k] End) (f : Symbol X k) (hf : BoundedSymbol f) : H →ₗ[k] H where
  toFun := borelApply L f hf
  map_add' x y := by
    let μ := vectorMeasure L x + vectorMeasure L y + vectorMeasure L (x + y)
    obtain ⟨fs,hfs⟩ := approx_in_eLpNorm μ f hf
    have hx : vectorMeasure L x ≤ μ := (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
    have hy : vectorMeasure L y ≤ μ := (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
    have hxy : vectorMeasure L (x+y) ≤ μ := Measure.le_add_left le_rfl
    have h1 := tendsto_eval_continuous L (x+y) μ hxy fs f hf hfs
    have h2 := (tendsto_eval_continuous L x μ hx fs f hf hfs).add
      (tendsto_eval_continuous L y μ hy fs f hf hfs)
    exact tendsto_nhds_unique h1 (by simpa only [map_add] using h2)
  map_smul' c x := by
    let μ := vectorMeasure L x + vectorMeasure L (c • x)
    obtain ⟨fs,hfs⟩ := approx_in_eLpNorm μ f hf
    have h1 := tendsto_eval_continuous L (c • x) μ (Measure.le_add_left le_rfl) fs f hf hfs
    have h2 := (tendsto_eval_continuous L x μ (Measure.le_add_right le_rfl) fs f hf hfs).const_smul c
    exact tendsto_nhds_unique h1 (by simpa only [map_smul, RingHom.id_apply] using h2)

private theorem bound_borel (L : C(X,k) →⋆ₐ[k] End) (f : Symbol X k) (hf : BoundedSymbol f)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ x, ‖f.val x‖ ≤ C) (x : H) :
    ‖borelApply L f hf x‖ ≤ C * ‖x‖ := by
  rw [borelApply, (vmap_isometry L x).norm_map_of_map_zero (map_zero _), Lp.norm_toLp]
  have he : eLpNorm f.val 2 (vectorMeasure L x) ≤ eLpNorm (fun _ : X => C) 2 (vectorMeasure L x) :=
    eLpNorm_mono_ae (ae_of_all _ (fun a => by simpa [Real.norm_eq_abs, abs_of_nonneg hC] using h a))
  have hbound := ENNReal.toReal_mono ((memLp_const (μ := vectorMeasure L x) C).2.ne) he
  apply hbound.trans
  rw [eLpNorm_const' _ (by norm_num) (by norm_num), ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    vectorMeasure_mass, toReal_enorm,
    Real.norm_eq_abs, abs_of_nonneg hC]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

private def borelCLM (L : C(X,k) →⋆ₐ[k] End) (f : Symbol X k) (hf : BoundedSymbol f) : End :=
  let c := Classical.choose hf
  let C := max c 0
  (borelLinear L f hf).mkContinuous C (bound_borel L f hf C (le_max_right _ _)
    (fun x => (Classical.choose_spec hf x).trans (le_max_left _ _)))

private theorem times_bound {f g : Symbol X k} (hf : BoundedSymbol f) (hg : BoundedSymbol g) : BoundedSymbol (times f g) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨max A 0 * max B 0,fun x => ?_⟩
  change ‖f.val x * g.val x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ((hA x).trans (le_max_left _ _)) ((hB x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private theorem star_bound {f : Symbol X k} (hf : BoundedSymbol f) : BoundedSymbol (starSymbol f) := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A,fun x => by change ‖star (f.val x)‖ ≤ _; simpa using hA x⟩

private theorem eval_times_tendsto (μ : Measure X) (fs : ℕ → Symbol X k) (f g : Symbol X k)
    (hg : BoundedSymbol g)
    (h : Tendsto (fun n => eLpNorm ((fs n).val - f.val) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((times (fs n) g).val - (times f g).val) 2 μ) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hg
  let c : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hub := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) h (Or.inr ENNReal.coe_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa only [mul_zero] using hub) (fun _ => zero_le)
  intro n
  exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := c) (ae_of_all _ (fun x => by
    change ‖(fs n).val x * g.val x - f.val x * g.val x‖₊ ≤ c * ‖(fs n).val x - f.val x‖₊
    rw [← sub_mul, nnnorm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (show ‖g.val x‖₊ ≤ c from (hC x).trans (le_max_left _ _)) zero_le)) 2

private theorem times_comm_symbol (f g : Symbol X k) : times f g = times g f :=
  Subtype.ext (funext (fun _ => mul_comm _ _))

private theorem borel_times_continuous (L : C(X,k) →⋆ₐ[k] End) (f : C(X,k)) (g : Symbol X k)
    (hg : BoundedSymbol g) (x : H) :
    borelApply L (times (continuousSymbol f) g) (times_bound (continuous_bounded f) hg) x =
      L f (borelApply L g hg x) := by
  let μ := vectorMeasure L x
  obtain ⟨gs,hgs⟩ := approx_in_eLpNorm μ g hg
  have hl := (L f).continuous.continuousAt.tendsto.comp (tendsto_eval_continuous L x μ le_rfl gs g hg hgs)
  have hr := tendsto_eval L x μ le_rfl (fun n => times (continuousSymbol (gs n)) (continuousSymbol f))
    (times g (continuousSymbol f)) (fun n => times_bound (continuous_bounded _) (continuous_bounded _))
    (times_bound hg (continuous_bounded _)) (eval_times_tendsto μ _ _ _ (continuous_bounded f) hgs)
  have eqseq (n : ℕ) :
      borelApply L (times (continuousSymbol (gs n)) (continuousSymbol f))
        (times_bound (continuous_bounded _) (continuous_bounded _)) x = L f (L (gs n) x) := by
    change borelApply L (continuousSymbol (gs n * f)) _ x = _
    rw [borel_continuous L _ _ (continuous_bounded _), mul_comm (gs n) f, map_mul, mul_apply_eq_comp]
  have he := tendsto_nhds_unique (hr.congr fun n => eqseq n) hl
  have heq := times_comm_symbol (continuousSymbol f) g
  unfold borelApply at he ⊢
  refine Eq.trans ?_ he
  apply congrArg (vmap L x)
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_of_bound μ (times (continuousSymbol f) g)
      (times_bound (continuous_bounded f) hg)),
    MemLp.coeFn_toLp (memLp_of_bound μ (times g (continuousSymbol f))
      (times_bound hg (continuous_bounded f)))] with z h1 h2
  rw [h1, h2, heq]

private theorem borel_times_apply (L : C(X,k) →⋆ₐ[k] End) (f g : Symbol X k)
    (hf : BoundedSymbol f) (hg : BoundedSymbol g) (x : H) :
    borelApply L (times f g) (times_bound hf hg) x = borelApply L f hf (borelApply L g hg x) := by
  let y := borelApply L g hg x
  let μ := vectorMeasure L x + vectorMeasure L y
  obtain ⟨fs,hfs⟩ := approx_in_eLpNorm μ f hf
  have hl := tendsto_eval L x μ (Measure.le_add_right le_rfl) (fun n => times (continuousSymbol (fs n)) g)
    (times f g) (fun n => times_bound (continuous_bounded _) hg) (times_bound hf hg)
    (eval_times_tendsto μ _ _ _ hg hfs)
  have hr := tendsto_eval_continuous L y μ (Measure.le_add_left le_rfl) fs f hf hfs
  exact tendsto_nhds_unique (hl.congr fun n => borel_times_continuous L (fs n) g hg x) hr

private theorem borel_inner_star (L : C(X,k) →⋆ₐ[k] End) (f : Symbol X k) (hf : BoundedSymbol f)
    (x y : H) : inner k x (borelApply L (starSymbol f) (star_bound hf) y) = inner k (borelApply L f hf x) y := by
  let μ := vectorMeasure L x + vectorMeasure L y
  obtain ⟨fs,hfs⟩ := approx_in_eLpNorm μ f hf
  have hfs' : Tendsto (fun n => eLpNorm (⇑(star (fs n)) - (starSymbol f).val) 2 μ) atTop (𝓝 0) := by
    convert hfs using 1
    funext n
    have hn (a : X) : ‖(⇑(star (fs n)) - (starSymbol f).val) a‖ = ‖(⇑(fs n) - f.val) a‖ := by
      change ‖star ((fs n) a) - star (f.val a)‖ = _
      rw [← star_sub, norm_star]
      rfl
    exact le_antisymm (eLpNorm_mono_ae (ae_of_all _ fun a => (hn a).le))
      (eLpNorm_mono_ae (ae_of_all _ fun a => (hn a).ge))
  have hx := tendsto_eval_continuous L x μ (Measure.le_add_right le_rfl) fs f hf hfs
  have hy := tendsto_eval_continuous L y μ (Measure.le_add_left le_rfl) (fun n => star (fs n))
    (starSymbol f) (star_bound hf) hfs'
  have hl := tendsto_const_nhds.inner hy (𝕜 := k) (x := x)
  have hr := hx.inner (tendsto_const_nhds (x := y)) (𝕜 := k)
  have hseq n : inner k x (L (star (fs n)) y) = inner k (L (fs n) x) y := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact tendsto_nhds_unique (hl.congr fun n => hseq n) hr

private theorem tendsto_eLpNorm_of_bp (μ : Measure X) [IsFiniteMeasure μ] (fs : ℕ → Symbol X k)
    (f : Symbol X k) (hp : BP fs f) : Tendsto (fun n => eLpNorm ((fs n).val - f.val) 2 μ) atTop (𝓝 0) := by
  obtain ⟨ht,C,hC⟩ := hp
  let b : ℝ := max C 0 + max C 0
  let q : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (‖(fs n).val x - f.val x‖ ^ 2)
  have hf (x : X) : ‖f.val x‖ ≤ C := le_of_tendsto' (ht x).norm (fun n => hC n x)
  have hb (n : ℕ) (x : X) : ‖(fs n).val x - f.val x‖ ≤ b :=
    (norm_sub_le _ _).trans (add_le_add ((hC n x).trans (le_max_left _ _)) ((hf x).trans (le_max_left _ _)))
  have hq : Tendsto (fun n => ∫⁻ x, q n x ∂μ) atTop (𝓝 0) := by
    have he := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := q) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (b^2)) (fun n => (((fs n).property.sub f.property).norm.pow_const 2).ennreal_ofReal)
      (fun n => ae_of_all _ (fun x => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb n x) 2)))
      (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
      (ae_of_all _ (fun x => by
        have hd := (ht x).sub (tendsto_const_nhds (x := f.val x))
        have hd' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd.norm.pow 2)
        simpa [q, Function.comp_def] using hd'))
    simpa using he
  have hpow := (ENNReal.continuous_rpow_const (y := (1/2:ℝ))).continuousAt.tendsto.comp hq
  rw [show (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 from ENNReal.zero_rpow_of_pos (by norm_num)] at hpow
  convert hpow using 1
  funext n
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num
  congr 2
  funext x
  simp [q, ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

private theorem borel_representation (L : C(X,k) →⋆ₐ[k] End) :
    let B : BoundedSymbols X k → End := fun f => borelCLM L f.val f.property
    BoundedHom B ∧ BoundedWeakBP B ∧
    (∀ f : C(X,k), B ⟨continuousSymbol f,continuous_bounded f⟩ = L f) := by
  dsimp only
  refine ⟨⟨inferInstance, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    ext x : 1
    change borelApply L (constant c) hc x = c • x
    have h := borel_continuous L (ContinuousMap.const X c) x hc
    change borelApply L (constant c) hc x = (L (algebraMap k C(X,k) c)) x at h
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one] at h
    exact h
  · intro f g hf hg ha hm
    constructor
    · ext x : 1
      change borelApply L (plus f g) ha x = borelApply L f hf x + borelApply L g hg x
      unfold borelApply
      change vmap L x (((memLp_of_bound (vectorMeasure L x) f hf).add
        (memLp_of_bound (vectorMeasure L x) g hg)).toLp (f.val + g.val)) = _
      rw [MemLp.toLp_add, map_add]
    · ext x : 1
      exact borel_times_apply L f g hf hg x
  · intro f hf hs
    ext ⟨x,y⟩
    change y = borelApply L (starSymbol f) hs x ↔ ∀ a b, b = borelApply L f hf a → inner k a y = inner k b x
    constructor
    · rintro rfl a b rfl
      exact borel_inner_star L f hf a x
    · intro h
      exact ext_inner_left k (fun a => (h a _ rfl).trans (borel_inner_star L f hf a x).symm)
  · intro fs f hfs hf hp x y
    change Tendsto (fun n => inner k x (borelApply L (fs n) (hfs n) y)) atTop
      (𝓝 (inner k x (borelApply L f hf y)))
    exact tendsto_const_nhds.inner (tendsto_eval L y (vectorMeasure L y) le_rfl fs f hfs hf
      (tendsto_eLpNorm_of_bp (vectorMeasure L y) fs f hp))
  · intro f
    ext x : 1
    exact borel_continuous L f x (continuous_bounded f)

end ContinuousExtension

section Finish

variable {k H : Type*} [RCLike k] [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]

private theorem boundedJoint_complex {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : ι → E →L[ℂ] E) (hn : ∀ i, IsStarNormal (T i))
    (hc : ∀ i j, Commute (T i) (T j)) : BoundedJoint T := by
  letI := generated_commutative T hn hc
  exact ⟨jointSpectrum T, inferInstance, inferInstance, jointHom T, jointCoordinate T, jointHom_coordinate T⟩

private theorem boundedJoint_real {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ι → E →L[ℝ] E) (hs : ∀ i, IsSelfAdjoint (T i))
    (hc : ∀ i j, Commute (T i) (T j)) : BoundedJoint T := by
  letI := complexifiedIPS (E := E)
  let U (i : ι) := complexifyHom (T i)
  have hu (i : ι) : IsSelfAdjoint (U i) := by
    change star (complexifyHom (T i)) = complexifyHom (T i)
    rw [← map_star, (hs i).star_eq]
  letI := generated_commutative U (fun i => (hu i).isStarNormal)
    (fun i j => (hc i j).map (complexifyHom (E := E)))
  exact ⟨jointSpectrum U, inferInstance, inferInstance, realJointHom T hs,
    fun i => realPartCoordinate (jointCoordinate U i), realJointHom_coordinate T hs⟩

private theorem boundedJoint_general {ι : Type*} [Fintype ι] (T : ι → H →L[k] H)
    (hn : ∀ i, IsStarNormal (T i)) (hc : ∀ i j, Commute (T i) (T j))
    (hs : (∀ c : k, star c = c) → ∀ i, IsSelfAdjoint (T i)) : BoundedJoint T := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := k) with hreal | him
  · let e : ℝ ≃+* k := (RCLike.realRingEquiv hreal).symm
    have he (c : ℝ) : e c = (c : k) := rfl
    have heNorm (c : ℝ) : ‖e c‖ = ‖c‖ := by rw [he, RCLike.norm_ofReal, Real.norm_eq_abs]
    have heStar (c : ℝ) : e (star c) = star (e c) := by simp [he, RCLike.star_def]
    have heRe (c : ℝ) : RCLike.re (e c) = RCLike.re c := by simp [he]
    have hstar (c : k) : star c = c := by
      apply RCLike.conj_eq_iff_re.mpr
      exact (RCLike.realRingEquiv hreal).symm_apply_apply c
    apply boundedJoint_transfer e heNorm heStar heRe T
    letI := scalarCopyIPS (H := H) e heNorm heStar heRe
    let U := toScalarCopy e heNorm heStar heRe ∘ T
    change BoundedJoint U
    apply boundedJoint_real U
    · intro i
      change star (toScalarCopy e heNorm heStar heRe (T i)) = toScalarCopy e heNorm heStar heRe (T i)
      rw [← toScalarCopy_star, (hs hstar i).star_eq]
    · intro i j
      apply ContinuousLinearMap.ext
      intro x
      exact DFunLike.congr_fun (hc i j).eq x
  · let e : ℂ ≃+* k := (RCLike.complexRingEquiv him).symm
    have heNorm (c : ℂ) : ‖e c‖ = ‖c‖ := (RCLike.complexLinearIsometryEquiv him).symm.norm_map c
    have heStar (c : ℂ) : e (star c) = star (e c) := by
      change ((star c).re : k) + (star c).im * RCLike.I = star ((c.re : k) + c.im * RCLike.I)
      simp [RCLike.star_def, RCLike.conj_I]
    have heRe (c : ℂ) : RCLike.re (e c) = RCLike.re c := by
      change RCLike.re ((c.re : k) + c.im * RCLike.I) = c.re
      simp [RCLike.I_re]
    apply boundedJoint_transfer e heNorm heStar heRe T
    letI := scalarCopyIPS (H := H) e heNorm heStar heRe
    let U := toScalarCopy e heNorm heStar heRe ∘ T
    change BoundedJoint U
    apply boundedJoint_complex U
    · intro i
      constructor
      apply ContinuousLinearMap.ext
      intro x
      change ((star (toScalarCopy e heNorm heStar heRe (T i))) * U i) x =
        (U i * (star (toScalarCopy e heNorm heStar heRe (T i)))) x
      rw [← toScalarCopy_star]
      exact DFunLike.congr_fun (hn i).star_comm_self.eq x
    · intro i j
      apply ContinuousLinearMap.ext
      intro x
      exact DFunLike.congr_fun (hc i j).eq x

private theorem spectral_general_proof {d : ℕ} (A : Fin d → Relation H)
    (hA : ∀ j, SpectralAdmissible (k := k) (A j))
    (hcomm : ∀ i j, i ≠ j → StronglyCommute (k := k) (A i) (A j)) :
    ∃! F : Symbol (Fin d → k) k → Relation H, Calculus F ∧ ∀ j, F (fullCoordinate j) = A j := by
  let hN (j : Fin d) := (hA j).1
  let T := transformFamily A hN
  obtain ⟨X,m,hX,L,f,hf⟩ := boundedJoint_general T (transformFamily_normal A hN)
    (transformFamily_commute A hN hcomm) (transformFamily_real A hA)
  letI := m
  letI := hX
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let B : BoundedSymbols X k → H →L[k] H := fun g => borelCLM L g.val g.property
  obtain ⟨hB,hbp,hBL⟩ := borel_representation L
  let Ψ := extended B
  have hΨ : Calculus Ψ := extended_calculus B hB hbp
  have he (i : Fin d × Bool) : Ψ (continuousSymbol (f i)) = boundedGraph (T i) := by
    rw [show Ψ (continuousSymbol (f i)) = boundedGraph (B ⟨_, continuous_bounded (f i)⟩)
      from extended_calibration B hB hbp _ (continuous_bounded (f i))]
    exact congrArg boundedGraph ((hBL (f i)).trans (hf i))
  obtain ⟨G,hG,hcoord⟩ := recover_calculus A hN Ψ hΨ
    (fun j => continuousSymbol (f (j,false))) (fun j => continuousSymbol (f (j,true)))
    (fun j => he (j,false)) (fun j => he (j,true))
  exact ⟨G, ⟨hG,hcoord⟩, fun F hF => unique_full F G hF.1 hG (fun j => (hF.2 j).trans (hcoord j).symm)⟩

end Finish

end QAlgorithms.Papers.Independent.Claimed50.P05

open QAlgorithms.Papers.Independent.Claimed50.P05

variable {k : Type*} [RCLike k]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace k H] [instComplete : CompleteSpace H]

set_option linter.unusedSectionVars false in
set_option linter.style.haveILetI false in
include instComplete in
/-- Haase's general spectral theorem with equality of the unbounded operator graphs. -/
theorem solution {d : ℕ} (A : Fin d → Relation H)
    (hH : CompleteSpace H) (hA : ∀ j, SpectralAdmissible (k := k) (A j))
    (hcomm : ∀ i j, i ≠ j → StronglyCommute (k := k) (A i) (A j)) :
    ∃! F : QAlgorithms.Papers.Independent.Claimed50.P05.Symbol (Fin d → k) k → Relation H,
      Calculus F ∧ ∀ j, F (fullCoordinate j) = A j := by
  letI := hH
  exact spectral_general_proof A hA hcomm
