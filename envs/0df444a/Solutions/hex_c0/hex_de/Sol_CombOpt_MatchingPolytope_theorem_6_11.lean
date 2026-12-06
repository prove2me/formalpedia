-- Prove2me | solution 1 for CombOpt.MatchingPolytope.theorem_6_11
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:23:30.867713+00:00
-- url     : https://prove2.me/submissions/10c89432-9406-4798-b85e-f878cd7dcb5b

import Mathlib
import Definitions.hex_61.hex_d4.Def_CombOpt_MatchingPolytope_IsPolyhedron
import Definitions.hex_2c.hex_f8.Def_CombOpt_MatchingPolytope_IsPolytope
import Definitions.hex_f0.hex_47.Def_CombOpt_MatchingPolytope_IsValid
import Definitions.hex_a8.hex_18.Def_CombOpt_MatchingPolytope_IsSupportingHyperplane
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_b6.hex_be.Def_CombOpt_MatchingPolytope_IsVertex

open Set Filter Topology CombOpt.MatchingPolytope
open scoped Matrix

private lemma finite_vertex_hull {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (hP : IsPolytope P) :
    {v | IsVertex P v}.Finite ∧ P = convexHull ℝ {v | IsVertex P v} := by
  classical
  obtain ⟨⟨m,A,b,hP⟩,l,u,hbounds⟩ := hP
  have mem {x} : x ∈ P ↔ ∀ i, A i ⬝ᵥ x ≤ b i := by rw [hP]; rfl
  let active (x : ι → ℝ) := Finset.univ.filter (fun i => A i ⬝ᵥ x = b i)
  have unique {x} (hx : x ∈ P.extremePoints ℝ) {y} (hy : y ∈ P)
      (he : ∀ i ∈ active x, A i ⬝ᵥ y = b i) : y = x := by
    have hxP := mem.mp hx.1
    have hrow (i : Fin m) (t : ℝ) : A i ⬝ᵥ (x + t • (x-y)) = A i ⬝ᵥ x + t * (A i ⬝ᵥ x - A i ⬝ᵥ y) := by rw [dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul]
    have eventual : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, A i ⬝ᵥ (x + t • (x-y)) ≤ b i := by
      apply eventually_all.mpr; intro i
      by_cases eq : A i ⬝ᵥ x = b i
      · have eq' := he i (by simp [active,eq]); exact Eventually.of_forall fun t => by simp [hrow,eq,eq']
      · have hs := lt_of_le_of_ne (hxP i) eq
        have hc : Continuous (fun t : ℝ => A i ⬝ᵥ x + t * (A i ⬝ᵥ x - A i ⬝ᵥ y)) := continuous_const.add (continuous_id.mul continuous_const)
        have ht : Tendsto (fun t : ℝ => A i ⬝ᵥ x + t * (A i ⬝ᵥ x - A i ⬝ᵥ y)) (𝓝[>] 0) (𝓝 (A i ⬝ᵥ x)) := by simpa only [zero_mul,add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        exact (ht.eventually_lt_const hs).mono fun t h => (hrow i t).symm ▸ h.le
    obtain ⟨t,ht,ht0⟩ := (eventual.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
    apply hx.2 hy (mem.mpr ht)
    refine ⟨t/(1+t),1/(1+t), by positivity, by positivity, ?_, ?_⟩
    · field_simp; ring
    · ext j; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; field_simp; ring
  have finite : (P.extremePoints ℝ).Finite := by
    apply Set.Finite.of_finite_image (f := active) (Set.toFinite _)
    intro x hx y hy hxy
    exact unique hy hx.1 (fun i hi => (Finset.mem_filter.mp (hxy.symm ▸ hi : i ∈ active x)).2)
  have vertices : {x | IsVertex P x} = P.extremePoints ℝ := by
    ext x; constructor
    · rintro ⟨hx,hface⟩
      refine mem_extremePoints_iff_left.mpr ⟨hx,?_⟩
      intro y hy z hz hseg
      rcases hface with h | h | ⟨w,t,⟨_,hv,_⟩,h⟩
      · exact ((Set.singleton_nonempty x).ne_empty h).elim
      · exact (h.symm ▸ hy : y ∈ ({x} : Set (ι → ℝ)))
      · obtain ⟨c,d,hc,hd,hcd,heq⟩ := hseg
        have hxt : w ⬝ᵥ x = t := (h ▸ (mem_singleton x) : x ∈ P ∩ {z | w ⬝ᵥ z = t}).2
        have hlin := congrArg (fun z => w ⬝ᵥ z) heq
        simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at hlin
        rw [hxt] at hlin
        have hyt : w ⬝ᵥ y = t := by
          apply le_antisymm (hv hy); by_contra! bad
          nlinarith [mul_pos hc (sub_pos.mpr bad),mul_nonneg hd.le (sub_nonneg.mpr (hv hz)),congrArg (fun r : ℝ => r*t) hcd]
        exact (h.symm ▸ (show y ∈ P ∩ {z | w ⬝ᵥ z = t} from ⟨hy,hyt⟩) : y ∈ ({x} : Set (ι → ℝ)))
    · intro hx
      refine ⟨hx.1,?_⟩
      let w := ∑ i ∈ active x, A i
      let t := ∑ i ∈ active x, b i
      have valid : IsValid P w t := fun z hz => by change (∑ i ∈ active x, A i) ⬝ᵥ z ≤ _; rw [sum_dotProduct]; exact Finset.sum_le_sum fun i _ => mem.mp hz i
      have tight : w ⬝ᵥ x = t := by change (∑ i ∈ active x, A i) ⬝ᵥ x = _; rw [sum_dotProduct]; exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      have face : ({x} : Set (ι → ℝ)) = P ∩ {z | w ⬝ᵥ z = t} := by
        ext z; constructor
        · rintro rfl; exact ⟨hx.1,tight⟩
        · rintro ⟨hz,hz'⟩
          apply unique hx hz
          apply (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ active x) => mem.mp hz i).mp
          simpa only [w,t,sum_dotProduct,mem_ofPred_eq] using hz'
      by_cases hw : w = 0
      · right; left; rw [face]; apply Set.inter_eq_left.mpr; intro z hz; change w ⬝ᵥ z = t; simpa [hw] using tight
      · exact Or.inr (Or.inr ⟨w,t,⟨hw,valid,⟨x,hx.1,tight⟩⟩,face⟩)
  have closed : IsClosed P := by
    have hi : P = ⋂ i, {x | A i ⬝ᵥ x ≤ b i} := by ext x; simp [mem,Set.mem_iInter]
    rw [hi]; exact isClosed_iInter fun i => isClosed_le (continuous_const.dotProduct continuous_id) continuous_const
  have comp : IsCompact P := isCompact_Icc.of_isClosed_subset closed (fun x hx => hbounds x hx)
  have conv : Convex ℝ P := by
    intro x hx y hy c d hc hd hcd; apply mem.mpr; intro i; rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr (mem.mp hx i)),mul_nonneg hd (sub_nonneg.mpr (mem.mp hy i)),congrArg (fun r : ℝ => r * b i) hcd]
  rw [vertices]
  exact ⟨finite, ((finite.isClosed_convexHull ℝ).closure_eq.symm.trans (closure_convexHull_extremePoints comp conv)).symm⟩


open Set CombOpt.MatchingPolytope
open scoped Matrix

private lemma separate_bounds {J K : Type*} [Fintype J] [Fintype K] (l : J → ℝ) (u : K → ℝ)
    (h : ∀ j k, l j ≤ u k) : ∃ t : ℝ, (∀ j, l j ≤ t) ∧ ∀ k, t ≤ u k := by
  classical
  cases isEmpty_or_nonempty J with
  | inl he =>
    cases isEmpty_or_nonempty K with
    | inl hk => exact ⟨0,isEmptyElim,isEmptyElim⟩
    | inr hk =>
      obtain ⟨k,_,hmin⟩ := Finset.univ.exists_min_image u Finset.univ_nonempty
      exact ⟨u k,isEmptyElim,fun i => hmin i (Finset.mem_univ _)⟩
  | inr hj =>
    obtain ⟨j,_,hmax⟩ := Finset.univ.exists_max_image l Finset.univ_nonempty
    exact ⟨l j,fun i => hmax i (Finset.mem_univ _),h j⟩

private lemma eliminate_scalar {J : Type*} [Fintype J] (c v b : J → ℝ) :
    (∃ t : ℝ, ∀ i, v i + c i * t ≤ b i) ↔
    (∀ i, c i = 0 → v i ≤ b i) ∧ ∀ i k, c i < 0 → 0 < c k →
       c k * v i - c i * v k ≤ c k * b i - c i * b k := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun i e => by simpa [e] using h i,?_⟩
    intro i k hi hk
    nlinarith [mul_nonneg hk.le (sub_nonneg.mpr (h i)),mul_nonneg (neg_nonneg.mpr hi.le) (sub_nonneg.mpr (h k))]
  · rintro ⟨hz,hp⟩
    classical
    obtain ⟨t,htl,htu⟩ := separate_bounds (J := {i // c i < 0}) (K := {i // 0 < c i})
      (fun i => (b i-v i)/c i) (fun k => (b k-v k)/c k) (by
        intro i k
        apply (div_le_iff_of_neg i.property).mpr
        rw [div_mul_eq_mul_div, div_le_iff₀ k.property]
        linarith [hp i k i.property k.property])
    refine ⟨t,fun i => ?_⟩
    rcases lt_trichotomy (c i) 0 with h | h | h
    · have hh := (div_le_iff_of_neg h).mp (htl ⟨i,h⟩); linarith
    · simpa [h] using hz i h
    · have hh := (le_div_iff₀ h).mp (htu ⟨i,h⟩); linarith

private noncomputable def fmMix {J V : Type*} [AddCommGroup V] [Module ℝ V] (c : J → ℝ) (a : J → V) :
    {j // c j = 0} ⊕ ({i // c i < 0} × {k // 0 < c k}) → V :=
  Sum.elim (fun j => a j) (fun p => c p.2 • a p.1 - c p.1 • a p.2)

private lemma projection_polyhedron {ι : Type*} [Fintype ι] (n : ℕ) {J : Type*} [Fintype J]
    (A : J → ι → ℝ) (B : J → Fin n → ℝ) (b : J → ℝ) :
    IsPolyhedron {x | ∃ y : Fin n → ℝ, ∀ j, A j ⬝ᵥ x + B j ⬝ᵥ y ≤ b j} := by
  classical
  induction n generalizing J with
  | zero =>
    let e := Fintype.equivFin J
    refine ⟨_,fun k => A (e.symm k),fun k => b (e.symm k),?_⟩
    ext x; constructor
    · rintro ⟨y,hy⟩ k; simpa [dotProduct] using hy (e.symm k)
    · intro hx; refine ⟨0,fun j => ?_⟩; simpa [e] using hx (e j)
  | succ n ih =>
    let c := fun j => B j 0
    let D := fun j (i : Fin n) => B j i.succ
    have eq : {x | ∃ y : Fin (n+1) → ℝ, ∀ j, A j ⬝ᵥ x + B j ⬝ᵥ y ≤ b j} =
        {x | ∃ y : Fin n → ℝ, ∀ j, fmMix c A j ⬝ᵥ x + fmMix c D j ⬝ᵥ y ≤ fmMix c b j} := by
      ext x
      have split (y : Fin (n+1) → ℝ) (j : J) : B j ⬝ᵥ y = c j * y 0 + D j ⬝ᵥ (fun i => y i.succ) := Fin.sum_univ_succ _
      have reduce (z : Fin n → ℝ) : (∃ t : ℝ, ∀ j, (A j ⬝ᵥ x + D j ⬝ᵥ z) + c j*t ≤ b j) ↔
          ∀ j, fmMix c A j ⬝ᵥ x + fmMix c D j ⬝ᵥ z ≤ fmMix c b j := by
        rw [eliminate_scalar]; constructor
        · rintro ⟨hz,hp⟩ (i|⟨i,k⟩)
          · exact hz i i.property
          · simpa only [fmMix,Sum.elim_inr,sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_add] using (by linarith [hp i k i.property k.property] : c k*(A i ⬝ᵥ x)-c i*(A k ⬝ᵥ x)+(c k*(D i ⬝ᵥ z)-c i*(D k ⬝ᵥ z)) ≤ c k*b i-c i*b k)
        · intro h; constructor
          · intro i hi; exact h (.inl ⟨i,hi⟩)
          · intro i k hi hk
            have hh := h (.inr (⟨i,hi⟩,⟨k,hk⟩))
            simp only [fmMix,Sum.elim_inr,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hh
            linarith
      constructor
      · rintro ⟨y,hy⟩
        refine ⟨fun i => y i.succ,(reduce _).mp ⟨y 0,fun j => ?_⟩⟩
        simpa only [split,add_left_comm,add_comm,add_assoc] using hy j
      · rintro ⟨z,hz⟩
        obtain ⟨t,ht⟩ := (reduce z).mpr hz
        refine ⟨Fin.cons t z,fun j => ?_⟩
        simpa only [split,Fin.cons_zero,Fin.cons_succ,add_left_comm,add_comm,add_assoc] using ht j
    rw [eq]; exact ih (fmMix c A) (fmMix c D) (fmMix c b)

private lemma hull_weights {ι : Type*} [Fintype ι] {n : ℕ} (v : Fin n → ι → ℝ) (x : ι → ℝ) :
    x ∈ convexHull ℝ (range v) ↔ ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ (∑ i, y i • v i) = x := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s,w,hn,ho,hx⟩
    refine ⟨fun i => if i ∈ s then w i else 0,fun i => by by_cases h : i ∈ s <;> simp [h,hn],?_,?_⟩
    · simpa using ho
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ ho] at hx
      simpa only [ite_smul,zero_smul,Finset.sum_ite_mem,Finset.univ_inter] using hx
  · rintro ⟨y,hn,ho,hx⟩
    exact ⟨Finset.univ,y,fun i _ => hn i,ho,(Finset.affineCombination_eq_linear_combination _ _ _ ho).trans hx⟩

private lemma hull_polyhedron {ι : Type*} [Fintype ι] {n : ℕ} (v : Fin n → ι → ℝ) :
    IsPolyhedron (convexHull ℝ (range v)) := by
  classical
  let J := Fin n ⊕ (Bool ⊕ (ι × Bool))
  let sign (d : Bool) : ℝ := if d then 1 else -1
  let A : J → ι → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun p => Pi.single p.1 (sign p.2)))
  let B : J → Fin n → ℝ := Sum.elim (fun j => Pi.single j (-1)) (Sum.elim (fun d _ => sign d) (fun p j => -(sign p.2) * v j p.1))
  let b : J → ℝ := Sum.elim (fun _ => 0) (Sum.elim sign (fun _ => 0))
  suffices e : convexHull ℝ (range v) = {x | ∃ y : Fin n → ℝ, ∀ j, A j ⬝ᵥ x + B j ⬝ᵥ y ≤ b j} by rw [e]; exact projection_polyhedron n A B b
  ext x; rw [hull_weights]; apply exists_congr; intro y
  have eq (i : ι) : (∑ j, y j • v j) i = ∑ j, v j i * y j := by simp [Finset.sum_apply,mul_comm]
  constructor
  · rintro ⟨hn,ho,hx⟩ (j|d|⟨i,d⟩)
    · simpa [A,B,b,single_dotProduct] using hn j
    · cases d <;> simp [A,B,b,sign,dotProduct,ho]
    · have h := (eq i).symm.trans (congrFun hx i)
      simp only [A,B,b,Sum.elim_inr,single_dotProduct]
      cases d <;> simp [sign,dotProduct,h]
  · intro h
    refine ⟨fun i => ?_,?_,?_⟩
    · simpa [A,B,b,single_dotProduct] using h (.inl i)
    · apply le_antisymm
      · simpa [A,B,b,sign,dotProduct] using h (.inr (.inl true))
      · simpa [A,B,b,sign,dotProduct] using h (.inr (.inl false))
    · ext i; rw [eq]; apply le_antisymm
      · have hh := h (.inr (.inr (i,false))); simp only [A,B,b,Sum.elim_inr,single_dotProduct] at hh; simp [sign,dotProduct] at hh; linarith
      · have hh := h (.inr (.inr (i,true))); simp only [A,B,b,Sum.elim_inr,single_dotProduct] at hh; simp [sign,dotProduct] at hh; linarith



theorem solution {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) :
    IsPolytope P ↔ ∃ V : Set (ι → ℝ), V.Finite ∧ P = convexHull ℝ V := by
  classical
  constructor
  · intro hP; obtain ⟨hf,he⟩ := finite_vertex_hull P hP; exact ⟨_,hf,he⟩
  · rintro ⟨V,hV,rfl⟩
    let _ := hV.fintype
    let e := Fintype.equivFin V
    let v (i : Fin (Fintype.card V)) : ι → ℝ := (e.symm i).1
    have he : range v = V := by
      ext x; constructor
      · rintro ⟨i,rfl⟩; exact (e.symm i).2
      · intro hx; exact ⟨e ⟨x,hx⟩,by simp [v]⟩
    refine ⟨he ▸ hull_polyhedron v,?_⟩
    have compact := hV.isCompact_convexHull ℝ
    have lows (i : ι) := compact.bddBelow_image (continuous_apply i).continuousOn
    have ups (i : ι) := compact.bddAbove_image (continuous_apply i).continuousOn
    exact ⟨fun i => (lows i).choose,fun i => (ups i).choose, fun x hx => ⟨fun i => (lows i).choose_spec (mem_image_of_mem _ hx),fun i => (ups i).choose_spec (mem_image_of_mem _ hx)⟩⟩
