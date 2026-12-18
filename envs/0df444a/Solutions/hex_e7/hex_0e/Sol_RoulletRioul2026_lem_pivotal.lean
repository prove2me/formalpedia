-- Prove2me | solution 1 for RoulletRioul2026.lem_pivotal
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T03:28:01.479857+00:00
-- url     : https://prove2.me/submissions/52ef5d4e-155c-4230-b939-cd84f55dd2d2

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

open Real Set Filter Topology RoulletRioul2026
noncomputable section
namespace Pivot

abbrev J := Icc (0 : ℝ) 1
abbrev U := Ioo (0 : ℝ) 1
def inv (f : ℝ → ℝ) := Function.invFunOn f J
def curve (f : ℝ → ℝ) (r x : ℝ) := f (r * inv f x)
def ratio (f : ℝ → ℝ) (r t : ℝ) := r * deriv f (r*t) / deriv f t

structure Hyp (f : ℝ → ℝ) : Prop where
  c : ContinuousOn f J
  a : StrictAntiOn f J
  d : ∀ t ∈ U, DifferentiableAt ℝ (deriv f) t
  n : ∀ t ∈ U, deriv f t < 0

variable {f : ℝ → ℝ} {r t x : ℝ}

lemma inside (hr : r ∈ U) (ht : t ∈ U) : r*t ∈ U :=
  ⟨mul_pos hr.1 ht.1, (mul_lt_of_lt_one_left ht.1 hr.2).trans ht.2⟩

lemma back (h : Hyp f) (ht : t ∈ J) : inv f (f t) = t :=
  h.a.injOn.leftInvOn_invFunOn ht

lemma right (h : Hyp f) (hx : x ∈ Icc (f 1) (f 0)) :
    inv f x ∈ J ∧ f (inv f x) = x :=
  Function.invFunOn_pos (intermediate_value_Icc' zero_le_one h.c hx)

lemma ic (h : Hyp f) : ContinuousOn (inv f) (Icc (f 1) (f 0)) := by
  rw [continuousOn_iff_isClosed]
  intro s hs
  refine ⟨f '' (J ∩ s), (isCompact_Icc.inter_right hs).image_of_continuousOn
    (h.c.mono inter_subset_left) |>.isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨⟨inv f y,⟨(right h h2).1,h1⟩,(right h h2).2⟩,h2⟩
  · rintro ⟨⟨a,⟨ha,hs'⟩,rfl⟩,hy⟩
    exact ⟨show inv f (f a) ∈ s by rwa [back h ha],hy⟩

lemma interior_inv (h : Hyp f) (hx : x ∈ Ioo (f 1) (f 0)) : inv f x ∈ U := by
  obtain ⟨ha,hb⟩ := right h (Ioo_subset_Icc_self hx)
  exact ⟨ha.1.lt_of_ne fun e => hx.2.ne (hb.symm.trans (congrArg f e.symm)),
    ha.2.lt_of_ne fun e => hx.1.ne ((congrArg f e.symm).trans hb)⟩

lemma interior_f (h : Hyp f) (ht : t ∈ U) : f t ∈ Ioo (f 1) (f 0) :=
  ⟨h.a (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2,
    h.a (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1⟩

lemma cc (h : Hyp f) (hr : r ∈ U) : ContinuousOn (curve f r) (Icc (f 1) (f 0)) := by
  apply h.c.comp (continuousOn_const.mul (ic h))
  intro y hy
  have hy' := (right h hy).1
  exact ⟨mul_nonneg hr.1.le hy'.1,(mul_le_of_le_one_left hy'.1 hr.2.le).trans hy'.2⟩

lemma dc (h : Hyp f) (hr : r ∈ U) (hx : x ∈ Ioo (f 1) (f 0)) :
    HasDerivAt (curve f r) (ratio f r (inv f x)) x := by
  have t := interior_inv h hx
  have a := h.n _ t
  have b := h.n _ (inside hr t)
  have i := HasDerivAt.of_local_left_inverse ((ic h).continuousAt (Icc_mem_nhds hx.1 hx.2))
    (differentiableAt_of_deriv_ne_zero a.ne).hasDerivAt a.ne
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using (right h hy).2)
  have d := (differentiableAt_of_deriv_ne_zero b.ne).hasDerivAt.comp x (i.const_mul r)
  convert d using 1 <;> try rfl
  unfold ratio
  ring

lemma rp (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) : 0 < ratio f r t / t :=
  div_pos (div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr.1 (h.n _ (inside hr ht)))
    (h.n _ ht)) ht.1

lemma dr (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) :
    HasDerivAt (ratio f r) (ratio f r t / t * (elasticity f (r*t) - elasticity f t)) t := by
  have a := (h.n _ ht).ne
  have b := (h.n _ (inside hr ht)).ne
  have c := ht.1.ne'
  have da := (h.d _ ht).hasDerivAt
  have db := (h.d _ (inside hr ht)).hasDerivAt
  have de := ((db.comp t ((hasDerivAt_id' t).const_mul r)).const_mul r).div da a
  convert de using 1 <;> try rfl
  unfold elasticity ratio
  simp only [Function.comp_apply]
  field_simp
  <;> ring

lemma posord (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) :
    deriv (ratio f r) t ≤ 0 ↔ elasticity f (r*t) ≤ elasticity f t := by
  rw [(dr h hr ht).deriv,← mul_zero (ratio f r t / t), mul_le_mul_iff_right₀ (rp h hr ht),sub_nonpos]

lemma negord (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) :
    deriv (ratio f r) t < 0 ↔ elasticity f (r*t) < elasticity f t := by
  rw [(dr h hr ht).deriv,← mul_zero (ratio f r t / t), mul_lt_mul_iff_right₀ (rp h hr ht),sub_neg]

lemma slope_at (h : Hyp f) (hr : r ∈ U) (ht : t ∈ U) :
    deriv (curve f r) (f t) = ratio f r t := by
  rw [(dc h hr (interior_f h ht)).deriv, back h (Ioo_subset_Icc_self ht)]

lemma weak (h : Hyp f)
    (hc : ∀ r ∈ U, ConvexOn ℝ (Icc (f 1) (f 0)) (curve f r)) :
    MonotoneOn (elasticity f) U := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e|e
  · exact le_of_eq (congrArg _ e)
  let r := x / y
  have hr : r ∈ U := ⟨div_pos hx.1 hy.1,(div_lt_one hy.1).mpr e⟩
  have hm := ((hc r hr).subset Ioo_subset_Icc_self (convex_Ioo _ _)).monotoneOn_deriv
    (fun _ hu => (dc h hr hu).differentiableAt)
  have ha : AntitoneOn (ratio f r) U := by
    intro a ha b hb hab
    rw [← slope_at h hr ha,← slope_at h hr hb]
    exact hm (interior_f h hb) (interior_f h ha)
      (h.a.antitoneOn (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab)
  have he : r*y = x := div_mul_cancel₀ _ hy.1.ne'
  rw [← he,← posord h hr hy,← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hy)]
  exact ha.derivWithin_nonpos

lemma strict (h : Hyp f)
    (hc : ∀ r ∈ U, StrictConvexOn ℝ (Icc (f 1) (f 0)) (curve f r)) :
    StrictMonoOn (elasticity f) U := by
  have hw := weak h (fun r hr => (hc r hr).convexOn)
  intro x hx y hy hxy
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  have hz : z ∈ U := ⟨hx.1.trans hxz,hzy.trans hy.2⟩
  let r := x/z
  have hr : r ∈ U := ⟨div_pos hx.1 hz.1,(div_lt_one hz.1).mpr hxz⟩
  have hm := ((hc r hr).subset Ioo_subset_Icc_self (convex_Ioo _ _)).strictMonoOn_deriv
    (fun _ hu => (dc h hr hu).differentiableAt)
  have lt : ratio f r y < ratio f r z := by
    rw [← slope_at h hr hy,← slope_at h hr hz]
    exact hm (interior_f h hy) (interior_f h hz)
      (h.a (Ioo_subset_Icc_self hz) (Ioo_subset_Icc_self hy) hzy)
  have sub : Icc z y ⊆ U := fun t ht => ⟨hz.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (ratio f r) hzy
    (fun _ hu => (dr h hr (sub hu)).continuousAt.continuousWithinAt)
    (fun _ hu => (dr h hr (sub (Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt)
  have ht' := sub (Ioo_subset_Icc_self ht)
  have hlt := (negord h hr ht').mp (he.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr hzy)))
  have heq : r*z = x := div_mul_cancel₀ _ hz.1.ne'
  exact (hw hx (inside hr ht') (heq.symm.le.trans (mul_le_mul_of_nonneg_left ht.1.le hr.1.le))).trans_lt
    (hlt.trans_le (hw ht' hy ht.2.le))

lemma rev (h : Hyp f) {y : ℝ} (hx : x ∈ Ioo (f 1) (f 0)) (hy : y ∈ Ioo (f 1) (f 0)) :
    (x ≤ y ↔ inv f y ≤ inv f x) ∧ (x < y ↔ inv f y < inv f x) := by
  obtain ⟨a,b⟩ := right h (Ioo_subset_Icc_self hx)
  obtain ⟨c,d⟩ := right h (Ioo_subset_Icc_self hy)
  simpa only [b,d] using And.intro (h.a.le_iff_ge a c) (h.a.lt_iff_gt a c)

lemma wback (h : Hyp f) (hw : MonotoneOn (elasticity f) U) (hr : r ∈ U) :
    ConvexOn ℝ (Icc (f 1) (f 0)) (curve f r) := by
  have ha : AntitoneOn (ratio f r) U := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun _ ht => (dr h hr ht).continuousAt.continuousWithinAt)
      (fun _ ht => (dr h hr (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    exact (posord h hr ht').mpr (hw (inside hr ht') ht' (mul_le_of_le_one_left ht'.1.le hr.2.le))
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (cc h hr)
  · rw [interior_Icc]
    exact fun _ hx => (dc h hr hx).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(dc h hr hx).deriv,(dc h hr hy).deriv]
  exact ha (interior_inv h hy) (interior_inv h hx) ((rev h hx hy).1.mp hxy)

lemma sback (h : Hyp f) (hw : StrictMonoOn (elasticity f) U) (hr : r ∈ U) :
    StrictConvexOn ℝ (Icc (f 1) (f 0)) (curve f r) := by
  have ha : StrictAntiOn (ratio f r) U := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun _ ht => (dr h hr ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    exact (negord h hr ht').mpr (hw (inside hr ht') ht' (mul_lt_of_lt_one_left ht'.1 hr.2))
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) (cc h hr)
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(dc h hr hx).deriv,(dc h hr hy).deriv]
  exact ha (interior_inv h hy) (interior_inv h hx) ((rev h hx hy).2.mp hxy)

end Pivot
open Pivot

theorem solution (φ : ℝ → ℝ) (hc : ContinuousOn φ (Icc 0 1)) (hd : StrictAntiOn φ (Icc 0 1))
    (h2 : ContDiffOn ℝ 2 φ (Ioo 0 1)) (hneg : ∀ θ ∈ Ioo (0 : ℝ) 1, deriv φ θ < 0) :
    ((∀ η ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (Icc (φ 1) (φ 0))
        (fun x => φ (η * Function.invFunOn φ (Icc 0 1) x))) ↔
      MonotoneOn (elasticity φ) (Ioo 0 1)) ∧
    ((∀ η ∈ Ioo (0 : ℝ) 1, StrictConvexOn ℝ (Icc (φ 1) (φ 0))
        (fun x => φ (η * Function.invFunOn φ (Icc 0 1) x))) ↔
      StrictMonoOn (elasticity φ) (Ioo 0 1)) := by
  have dd : ContDiffOn ℝ 1 (deriv φ) (Ioo 0 1) :=
    h2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h : Hyp φ := ⟨hc,hd,fun t ht =>
    (dd.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht), hneg⟩
  exact ⟨⟨weak h,fun hm _ hr => wback h hm hr⟩,⟨Pivot.strict h,fun hm _ hr => sback h hm hr⟩⟩

end
