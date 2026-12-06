-- Prove2me | solution 1 for CombOpt.MatroidIntersectionPolytope.theorem_6_29
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:25.880998+00:00
-- url     : https://prove2.me/submissions/be631f52-ac2b-4b2c-bf44-c23ff8929526

import Mathlib
import Definitions.hex_d6.hex_01.Def_CombOpt_MatroidIntersectionPolytope_polyhedron
import Definitions.hex_2c.hex_95.Def_CombOpt_MatroidIntersectionPolytope_IsTDI
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_0d.hex_92.Def_CombOpt_MatroidIntersectionPolytope_IsIntegralPolyhedron
import Theorems.hex_ab.hex_e8.Thm_LinearOptimization_farkas_inequality_form_fintype
import Mathlib
import Definitions.hex_d6.hex_01.Def_CombOpt_MatroidIntersectionPolytope_polyhedron
import Definitions.hex_5f.hex_8d.Def_CombOpt_MatroidIntersectionPolytope_IsRationalPolytope
import Definitions.hex_5f.hex_4a.Def_CombOpt_MatchingPolytope_IsFace
import Definitions.hex_0d.hex_92.Def_CombOpt_MatroidIntersectionPolytope_IsIntegralPolyhedron
import Definitions.hex_61.hex_d4.Def_CombOpt_MatchingPolytope_IsPolyhedron
import Definitions.hex_2c.hex_f8.Def_CombOpt_MatchingPolytope_IsPolytope
import Definitions.hex_f0.hex_47.Def_CombOpt_MatchingPolytope_IsValid
import Definitions.hex_a8.hex_18.Def_CombOpt_MatchingPolytope_IsSupportingHyperplane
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


open Set Filter Topology CombOpt.MatchingPolytope CombOpt.MatroidIntersectionPolytope
open scoped Matrix

private lemma hull_objective_bound {n : Type*} [Fintype n] (V : Set (n → ℝ)) (w : n → ℝ) (b : ℝ)
    (h : ∀ v ∈ V, w ⬝ᵥ v ≤ b) : ∀ x ∈ convexHull ℝ V, w ⬝ᵥ x ≤ b := by
  apply convexHull_min (t := {x | w ⬝ᵥ x ≤ b}) (fun x hx => h x hx)
  intro x hx y hy c d hc hd hcd
  change w ⬝ᵥ (c • x + d • y) ≤ b
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)).trans_eq (by rw [← add_mul,hcd,one_mul])

private lemma integral_exposed {n : Type*} [Fintype n] (S : Finset (n → ℝ)) (x : n → ℝ)
    (hx : x ∈ S) (w : n → ℝ) (hw : ∀ y ∈ S, y ≠ x → w ⬝ᵥ y < w ⬝ᵥ x)
    (h : ∀ a : n → ℤ, (∀ y ∈ S, (fun i => (a i : ℝ)) ⬝ᵥ y ≤ (fun i => (a i : ℝ)) ⬝ᵥ x) →
      ∃ k : ℤ, (fun i => (a i : ℝ)) ⬝ᵥ x = k) : ∃ z : n → ℤ, (fun i => (z i : ℝ)) = x := by
  classical
  let round (t : ℝ) (i : n) : ℤ := ⌊w i*t⌋
  have approx (i : n) : Tendsto (fun t : ℝ => (round t i : ℝ)/t) atTop (𝓝 (w i)) := by
    have lo : Tendsto (fun t : ℝ => w i - t⁻¹) atTop (𝓝 (w i)) := by simpa using (tendsto_const_nhds.sub tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => w i - t⁻¹) atTop (𝓝 (w i-0)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [le_div_iff₀ ht,sub_mul,inv_mul_cancel₀ ht.ne']; exact (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one (w i*t))).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (div_le_iff₀ ht).mpr (Int.floor_le _)
  have each (j : n) : ∃ k : ℤ, (k : ℝ) = x j := by
    let f (t : ℝ) (d : ℤ) (i : n) : ℤ := round t i + (Pi.single j d : n → ℤ) i
    have limit (y : n → ℝ) (d : ℤ) : Tendsto (fun t => (fun i => ((f t d i : ℤ) : ℝ)) ⬝ᵥ y / t) atTop (𝓝 (w ⬝ᵥ y)) := by
      simp only [dotProduct,div_eq_mul_inv,Finset.sum_mul]
      apply tendsto_finsetSum; intro i _
      have hd : Tendsto (fun t : ℝ => ((Pi.single j d : n → ℤ) i : ℝ)/t) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => ((Pi.single j d : n → ℤ) i : ℝ)*t⁻¹) atTop (𝓝 (((Pi.single j d : n → ℤ) i : ℝ)*0)))
      have ht := ((approx i).add hd).mul_const (y i)
      simpa only [f,Int.cast_add,div_eq_mul_inv,add_zero,add_mul,mul_right_comm] using ht
    have eventually_max (d : ℤ) : ∀ᶠ t in atTop, ∀ y ∈ S, (fun i => (f t d i : ℝ)) ⬝ᵥ y ≤ (fun i => (f t d i : ℝ)) ⬝ᵥ x := by
      apply (S.eventually_all).mpr; intro y hy
      by_cases he : y = x
      · exact Eventually.of_forall fun _ => he ▸ le_rfl
      · filter_upwards [(limit y d).eventually_lt (limit x d) (hw y hy he),eventually_gt_atTop (0 : ℝ)] with t ht hp
        exact (div_lt_div_iff_of_pos_right hp).mp ht |>.le
    obtain ⟨t,ha,hb⟩ := ((eventually_max 0).and (eventually_max 1)).exists
    obtain ⟨a,ha⟩ := h _ ha; obtain ⟨b,hb⟩ := h _ hb
    have fc (d : ℤ) : (fun i => (f t d i : ℝ)) = (fun i => (round t i : ℝ)) + Pi.single j (d : ℝ) := by
      ext i; by_cases he : j = i
      · subst i; simp [f]
      · simp [f,Pi.single_apply,he,Ne.symm he]
    rw [fc,add_dotProduct,single_dotProduct] at ha hb
    exact ⟨b-a,by push_cast; simp at ha hb; linarith⟩
  choose z hz using each; exact ⟨z,funext hz⟩


private lemma integral_optimum_iff {n : Type*} [Fintype n] (P : Set (n → ℝ)) (hP : IsRationalPolytope P) :
    IsIntegralPolyhedron P ↔
      ∀ w : n → ℤ, ∀ x ∈ P, (∀ x' ∈ P, ∑ j, (w j : ℝ) * x' j ≤ ∑ j, (w j : ℝ) * x j) →
        ∃ k : ℤ, ∑ j, (w j : ℝ) * x j = k := by
  classical
  constructor
  · intro hf w x hx hmax
    let a := fun j => (w j : ℝ)
    by_cases ha : a = 0
    · exact ⟨0,by change a ⬝ᵥ x = _; simp [ha]⟩
    let F := P ∩ {y | a ⬝ᵥ y = a ⬝ᵥ x}
    have hn : F.Nonempty := ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := hf F (Or.inr (Or.inr ⟨a,a ⬝ᵥ x,⟨ha,fun y hy => hmax y hy,hn⟩,rfl⟩)) hn
    refine ⟨∑ j, w j * z j,?_⟩
    change a ⬝ᵥ x = _
    rw [← hz.2]; simp [a,dotProduct]
  · intro h
    obtain ⟨⟨k,A,b,hA⟩,hb⟩ := hP
    have hp : IsPolytope P := ⟨⟨k,fun i j => (A i j : ℝ),fun i => (b i : ℝ),hA⟩,hb⟩
    let V := {x | IsVertex P x}
    obtain ⟨hf,hull⟩ := finite_vertex_hull P hp
    let S := hf.toFinset
    have hs {x} : x ∈ S ↔ IsVertex P x := hf.mem_toFinset
    have hull' : P = convexHull ℝ (↑S : Set (n → ℝ)) := by simpa only [S,Finite.coe_toFinset] using hull
    have ints (v) (hv : v ∈ S) : ∃ z : n → ℤ, (fun i => (z i : ℝ)) = v := by
      obtain ⟨hvp,hface⟩ := hs.mp hv
      have exposed : ∃ w : n → ℝ, ∀ y ∈ S, y ≠ v → w ⬝ᵥ y < w ⬝ᵥ v := by
        rcases hface with he | he | ⟨w,t,⟨_,valid,_⟩,he⟩
        · exact ((singleton_nonempty v).ne_empty he).elim
        · exact ⟨0,fun y hy hne => (hne (he.symm ▸ (hs.mp hy).1 : y ∈ ({v} : Set (n → ℝ)))).elim⟩
        · refine ⟨w,fun y hy hne => ?_⟩
          have ht := (he ▸ (mem_singleton v) : v ∈ P ∩ {z | w ⬝ᵥ z = t}).2
          change w ⬝ᵥ v = t at ht; rw [ht]; apply lt_of_le_of_ne (valid (hs.mp hy).1)
          intro eq; exact hne (he.symm ▸ (show y ∈ P ∩ {z | w ⬝ᵥ z = t} from ⟨(hs.mp hy).1,eq⟩) : y ∈ ({v} : Set (n → ℝ)))
      obtain ⟨w,hw⟩ := exposed
      apply integral_exposed S v hv w hw
      intro a ha; exact h a v hvp (fun y hy => hull_objective_bound _ _ _ ha y (hull' ▸ hy))
    intro F hface hn
    obtain ⟨x,hx⟩ := hn
    have sub (y) (hy : y ∈ F) : y ∈ P := by
      rcases hface with e | e | ⟨w,t,_,e⟩
      · simp [e] at hy
      · rwa [← e]
      · exact (e ▸ hy : y ∈ P ∩ {z | w ⬝ᵥ z = t}).1
    have sn : S.Nonempty := by
      by_contra! he; have hh := sub x hx; rw [hull',he] at hh; simpa using hh
    suffices hh : ∃ v ∈ S, v ∈ F by
      obtain ⟨v,hv,hf⟩ := hh; obtain ⟨z,hz⟩ := ints v hv; exact ⟨z,hz ▸ hf⟩
    rcases hface with e | e | ⟨w,t,⟨_,valid,_⟩,e⟩
    · simpa [e] using hx
    · obtain ⟨v,hv⟩ := sn; exact ⟨v,hv,e.symm ▸ (hs.mp hv).1⟩
    · obtain ⟨v,hv,hm⟩ := S.exists_max_image (fun z => w ⬝ᵥ z) sn
      obtain ⟨hxp,hxt⟩ := (e ▸ hx : x ∈ P ∩ {z | w ⬝ᵥ z = t})
      have hh := hull_objective_bound _ _ _ hm x (hull' ▸ hxp)
      exact ⟨v,hv,e.symm ▸ ⟨(hs.mp hv).1,le_antisymm (valid (hs.mp hv).1) (hxt ▸ hh)⟩⟩

open Set CombOpt.MatroidIntersectionPolytope
open scoped Matrix

theorem solution {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℚ) (b : m → ℚ)
    (hTDI : IsTDI A b) (hb : ∀ i, ∃ k : ℤ, b i = k)
    (hbdd : ∃ l u : n → ℝ, ∀ x ∈ polyhedron A b, l ≤ x ∧ x ≤ u) :
    IsIntegralPolyhedron (polyhedron A b) := by
  classical
  let f := Fintype.equivFin m
  have hp : IsRationalPolytope (polyhedron A b) := by
    refine ⟨⟨_,fun i => A (f.symm i),fun i => b (f.symm i),?_⟩,hbdd⟩
    ext x; constructor
    · exact fun h i => h (f.symm i)
    · intro h i; simpa using h (f i)
  apply (integral_optimum_iff _ hp).mpr
  intro w x hx hmax
  let e := Fintype.equivFin n
  let B : Matrix m (Fin (Fintype.card n)) ℝ := fun i j => A i (e.symm j)
  let c (j : Fin (Fintype.card n)) : ℝ := w (e.symm j)
  let d (i : m) : ℝ := b i
  let v := ∑ j, (w j : ℝ) * x j
  have feasible (y : Fin (Fintype.card n) → ℝ) : B.mulVec y ≤ d ↔ (fun i => y (e i)) ∈ polyhedron A b := by
    apply forall_congr'; intro i
    change (∑ j, (A i (e.symm j) : ℝ) * y j) ≤ _ ↔ _
    have ht := e.sum_comp (fun j => (A i (e.symm j) : ℝ)*y j)
    simpa using (show (∑ j, (A i (e.symm j) : ℝ)*y j) ≤ d i ↔ (∑ j, (A i (e.symm (e j)) : ℝ)*y (e j)) ≤ d i by rw [ht])
  have bfeas : ∃ y, B.mulVec y ≤ d := ⟨fun j => x (e.symm j),(feasible _).mpr (by simpa using hx)⟩
  obtain ⟨y,hy,hyA,hyb⟩ := (LinearOptimization.farkas_inequality_form_fintype B d c v bfeas).mp (by
    intro z hz
    have hh := hmax (fun j => z (e j)) ((feasible z).mp hz)
    have eq := e.sum_comp (fun j => c j * z j)
    simpa [dotProduct,← eq,c,v] using hh)
  have coefficient (j : n) : ∑ i, y i * (A i j : ℝ) = w j := by
    have hh := congrFun hyA (e j)
    change (∑ i, (A i (e.symm (e j)) : ℝ) * y i) = (w (e.symm (e j)) : ℝ) at hh
    simpa [mul_comm] using hh
  have weak (a : m → ℝ) (hn : 0 ≤ a) (ha : ∀ j, ∑ i, a i * (A i j : ℝ) = w j) : v ≤ ∑ i, a i * d i := by
    calc v = ∑ j, (∑ i, a i * (A i j : ℝ))*x j := by simp only [ha,v]
         _ = ∑ i, a i * (∑ j, (A i j : ℝ)*x j) := by simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]; rw [Finset.sum_comm]
         _ ≤ ∑ i, a i*d i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hn i)
  obtain ⟨z,hz,hzA,hzb⟩ := hTDI w ⟨x,hx,hmax⟩ ⟨y,hy,coefficient,fun a hn ha => hyb.trans (weak a hn ha)⟩
  have eq := le_antisymm (weak (fun i => (z i : ℝ)) (fun i => by change (0 : ℝ) ≤ z i; exact_mod_cast (hz i : (0 : ℤ) ≤ z i)) hzA) ((hzb y hy coefficient).trans hyb)
  choose k hk using hb
  refine ⟨∑ i, z i*k i,?_⟩
  change v = _; rw [eq]; simp [d,hk]
