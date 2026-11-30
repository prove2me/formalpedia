-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.eq_3_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:34:40.322842+00:00
-- url     : https://prove2.me/submissions/0393f2cb-7112-4319-b5ee-2ffd072b02be

import Theorems.hex_7a.hex_e7.Thm_IdentityTesting39_ExactRadius_eq_2_moment_region
import Theorems.hex_86.hex_ac.Thm_IdentityTesting39_ExactRadius_eq_7_tv_branches

open MeasureTheory Set
open scoped BigOperators

namespace IdentityTesting39.ExactRadius
namespace EQ3

/-! ## Costs -/

lemma convex_aux (β K c : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    ConvexOn ℝ (Ici 0) (fun x => x + β + K/(x+c)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [mem_Ici] at hx hy
  simp only [smul_eq_mul]
  have hu : 0 < x + c := by linarith
  have hv : 0 < y + c := by linarith
  have hw : a*x + b*y + c = a*(x+c) + b*(y+c) := by rw [← sub_eq_zero]; linear_combination (-c)*hab
  have hwpos : 0 < a*(x+c) + b*(y+c) := by
    rcases eq_or_lt_of_le ha with h | h
    · subst h; simp at hab; subst hab; simpa using hv
    · nlinarith [mul_pos h hu, mul_nonneg hb hv.le]
  have key : K/(a*x+b*y+c) ≤ a*(K/(x+c)) + b*(K/(y+c)) := by
    rw [hw]
    set u := x + c; set v := y + c
    rw [div_le_iff₀ hwpos]
    have e1 : (a*(K/u) + b*(K/v)) * (a*u + b*v) = K*(a^2 + b^2 + a*b*(u/v + v/u)) := by
      field_simp; ring
    rw [e1]
    have h2 : 2 ≤ u/v + v/u := by
      rw [div_add_div _ _ hv.ne' hu.ne', le_div_iff₀ (mul_pos hv hu)]
      nlinarith [sq_nonneg (u-v)]
    have h3 : (1:ℝ) = (a+b)^2 := by rw [hab]; norm_num
    nlinarith [mul_nonneg hK (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 h2))]
  have expand : a * (x + β + K / (x + c)) + b * (y + β + K / (y + c)) =
      a*x + b*y + (a+b)*β + (a*(K/(x+c)) + b*(K/(y+c))) := by ring
  rw [expand, hab]; linarith

lemma tc_zero : triangularCost 0 = fun r => r := by
  funext r; unfold triangularCost
  by_cases h : r = 0
  · simp [h]
  · simp only [sub_zero, add_zero]; rw [sq, mul_div_assoc, div_self h, mul_one]

lemma cc_zero : collisionCost 0 = fun w => w := by
  funext w; unfold collisionCost
  by_cases h : w = 0
  · simp [h]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [sq, mul_div_assoc, div_self h, mul_one]

lemma tc_convex (q : ℝ) (hq : 0 ≤ q) : ConvexOn ℝ (Ici (0:ℝ)) (triangularCost q) := by
  rcases eq_or_lt_of_le hq with h | h
  · subst h; rw [tc_zero]; exact convexOn_id (convex_Ici 0)
  · refine (convex_aux (-3*q) (4*q^2) q h (by positivity)).congr ?_
    intro r hr; simp only [mem_Ici] at hr
    unfold triangularCost
    have : r + q ≠ 0 := by linarith
    field_simp; ring

lemma cc_convex (q : ℝ) : ConvexOn ℝ (Ici (0:ℝ)) (collisionCost q) := by
  rcases eq_or_ne q 0 with h | h
  · subst h; rw [cc_zero]; exact convexOn_id (convex_Ici 0)
  · have hq2 : 0 < q^2 := by positivity
    refine (convex_aux (-q^2) (q^4) (q^2) hq2 (by positivity)).congr ?_
    intro w hw; simp only [mem_Ici] at hw
    unfold collisionCost
    have : w + q^2 ≠ 0 := by linarith
    have : q^2 + w ≠ 0 := by linarith
    field_simp; ring

lemma tc_cont (q : ℝ) (hq : 0 ≤ q) : ContinuousOn (triangularCost q) (Ici 0) := by
  rcases eq_or_lt_of_le hq with h | h
  · subst h; rw [tc_zero]; exact continuousOn_id
  · unfold triangularCost
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun r hr => by simp only [mem_Ici] at hr; linarith)

lemma cc_cont (q : ℝ) : ContinuousOn (collisionCost q) (Ici 0) := by
  rcases eq_or_ne q 0 with h | h
  · subst h; rw [cc_zero]; exact continuousOn_id
  · unfold collisionCost
    have hq2 : 0 < q^2 := by positivity
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun r hr => by simp only [mem_Ici] at hr; linarith)

lemma tc_nonneg (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ triangularCost q r :=
  div_nonneg (sq_nonneg _) (by linarith)

lemma cc_nonneg (q w : ℝ) (hw : 0 ≤ w) : 0 ≤ collisionCost q w :=
  div_nonneg (sq_nonneg _) (by positivity)

/-! ## Scalar moments -/

lemma int_mem01 (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ᵐ u ∂μ, 0 ≤ f u ∧ f u ≤ 1) : (∫ u, f u ∂μ) ∈ Icc (0:ℝ) 1 := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (h.mono fun u hu => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu.1, hu.2])
  refine ⟨integral_nonneg_of_ae (h.mono fun u hu => hu.1), ?_⟩
  calc (∫ u, f u ∂μ) ≤ ∫ _u, (1:ℝ) ∂μ := integral_mono_ae hi (integrable_const _) (h.mono fun u hu => hu.2)
    _ = 1 := by simp

lemma sm_bounds (q r w e d : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (h : ScalarMoments q r w e d) :
    r ∈ Icc (0:ℝ) 1 ∧ w ∈ Icc (0:ℝ) 1 ∧ e ∈ Icc (0:ℝ) 1 ∧ d ∈ Icc (0:ℝ) 1 := by
  obtain ⟨μ, hμ, hsupp, hr, hw, he, hd⟩ := h
  obtain ⟨hq0, hq1⟩ := hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr]; exact int_mem01 μ (fun u => u) continuous_id (hsupp.mono fun u hu => hu)
  · rw [hw]; refine int_mem01 μ (fun u => (u-q)^2) (by fun_prop) (hsupp.mono fun u hu => ?_)
    obtain ⟨h0, h1⟩ := hu
    exact ⟨sq_nonneg _, by nlinarith⟩
  · rw [he]; refine int_mem01 μ (fun u => max (u-q) 0) (by fun_prop) (hsupp.mono fun u hu => ?_)
    obtain ⟨h0, h1⟩ := hu
    exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  · rw [hd]; refine int_mem01 μ (fun u => max (q-u) 0) (by fun_prop) (hsupp.mono fun u hu => ?_)
    obtain ⟨h0, h1⟩ := hu
    exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩

lemma sm_w_zero (q r e d : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (h : ScalarMoments q r 0 e d) :
    e = 0 ∧ d = 0 := by
  obtain ⟨μ, hμ, hsupp, hr, hw, he, hd⟩ := h
  obtain ⟨hq0, hq1⟩ := hq
  have hi : Integrable (fun u => (u-q)^2) μ := Integrable.of_bound (by fun_prop) 1
    (hsupp.mono fun u hu => by
      obtain ⟨h0, h1⟩ := hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall
    (fun u => sq_nonneg (u-q))) hi).1 hw.symm
  have hq' : ∀ᵐ u ∂μ, u = q := hz.mono fun u hu => by
    simp only [Pi.zero_apply] at hu
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hu
    linarith
  constructor
  · rw [he, integral_congr_ae (g := fun _ => (0:ℝ)) (hq'.mono fun u hu => by simp [hu])]
    simp
  · rw [hd, integral_congr_ae (g := fun _ => (0:ℝ)) (hq'.mono fun u hu => by simp [hu])]
    simp

lemma sm_w_nonneg (q r w e d : ℝ) (h : ScalarMoments q r w e d) : 0 ≤ w := by
  obtain ⟨μ, hμ, hsupp, hr, hw, he, hd⟩ := h
  rw [hw]; exact integral_nonneg fun u => sq_nonneg _

lemma sm_dirac (q p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    ScalarMoments q p ((p-q)^2) (max (p-q) 0) (max (q-p) 0) := by
  refine ⟨Measure.dirac p, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ae_dirac_iff measurableSet_Icc).2 hp
  all_goals simp [integral_dirac]

/-! ## The per-coordinate moment set -/

def S (q : ℝ) : Set (Fin 4 → ℝ) := {v | ScalarMoments q (v 0) (v 1) (v 2) (v 3)}

def box : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ => Icc (0:ℝ) 1)

lemma S_sub_box (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : S q ⊆ box := by
  intro v hv
  obtain ⟨h0, h1, h2, h3⟩ := sm_bounds q _ _ _ _ hq hv
  rw [box, Set.mem_univ_pi]; intro j; fin_cases j <;> assumption

lemma sm_iff_hull (q r w e d : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ScalarMoments q r w e d ↔
      d = q - r + e ∧ ![r,w,e] ∈ convexHull ℝ (momentCurve q '' Icc (0 : ℝ) 1) := by
  obtain ⟨h1, h2, h3, -⟩ := eq_2_moment_region q r w e hq
  constructor
  · intro h; have hd := h3 d h; subst hd; exact ⟨rfl, h1.1 h⟩
  · rintro ⟨hd, hh⟩; subst hd; exact h1.2 hh

lemma sm_iff_cone (q r w e d : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ScalarMoments q r w e d ↔ d = q - r + e ∧ ScalarCone q r w e := by
  obtain ⟨h1, h2, h3, -⟩ := eq_2_moment_region q r w e hq
  constructor
  · intro h; have hd := h3 d h; subst hd; exact ⟨rfl, h2.1 h⟩
  · rintro ⟨hd, hh⟩; subst hd; exact h2.2 hh

lemma S_convex (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : Convex ℝ (S q) := by
  intro v hv v' hv' a b ha hb hab
  simp only [S, mem_ofPred_eq] at hv hv' ⊢
  rw [sm_iff_hull _ _ _ _ _ hq] at hv hv' ⊢
  obtain ⟨hd, hh⟩ := hv
  obtain ⟨hd', hh'⟩ := hv'
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hd, hd']
    linear_combination q * hab
  · have := (convex_convexHull ℝ (momentCurve q '' Icc (0 : ℝ) 1)) hh hh' ha hb hab
    convert this using 1
    ext j; fin_cases j <;> simp

lemma box_compact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)

lemma S_closed (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : IsClosed (S q) := by
  have hS : S q = {v | v ∈ box ∧ v 3 = q - v 0 + v 2 ∧ ScalarCone q (v 0) (v 1) (v 2)} := by
    ext v; constructor
    · intro hv
      refine ⟨S_sub_box q hq hv, ?_⟩
      simp only [S, mem_ofPred_eq] at hv
      exact (sm_iff_cone _ _ _ _ _ hq).1 hv
    · rintro ⟨-, h⟩
      simp only [S, mem_ofPred_eq]
      exact (sm_iff_cone _ _ _ _ _ hq).2 h
  have hbox : IsClosed box := isClosed_set_pi (fun _ _ => isClosed_Icc)
  rcases eq_or_ne q 0 with h0 | h0
  · subst h0
    rw [hS]
    simp only [ScalarCone, if_true]
    simp only [Set.ofPred_and]
    refine IsClosed.inter hbox ?_
    refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    exact IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      (isClosed_le (by fun_prop) (by fun_prop))
  · let T : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 3 ×ˢ Icc 0 3)
    let K6 : Set ((Fin 4 → ℝ) × (ℝ × ℝ × ℝ)) := {p | p.1 ∈ box ∧ p.2 ∈ T ∧
      p.1 3 = q - p.1 0 + p.1 2 ∧
      q*p.2.1 ≤ p.1 2 + q*p.2.1 ∧ p.1 2 + q*p.2.1 ≤ p.2.1 ∧
      0 ≤ p.1 0 - p.1 2 - q*p.2.1 ∧ p.1 0 - p.1 2 - q*p.2.1 ≤ q*(1-p.2.1) ∧
      (p.1 2 + q*p.2.1)^2 ≤ p.2.1*p.2.2.1 ∧
      (p.1 0 - p.1 2 - q*p.2.1)^2 ≤ (1-p.2.1)*p.2.2.2 ∧
      p.2.2.1 + p.2.2.2 ≤ p.1 1 + 2*q*p.1 0 - q^2 ∧
      p.1 1 + 2*q*p.1 0 - q^2 ≤ q*p.1 0 + p.1 2}
    have hT : IsCompact T := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hK6c : IsClosed K6 := by
      simp only [K6, Set.ofPred_and]
      refine IsClosed.inter (hbox.preimage continuous_fst) ?_
      refine IsClosed.inter (hT.isClosed.preimage continuous_snd) ?_
      refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      repeat' refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
    have hK6 : IsCompact K6 := (box_compact.prod hT).of_isClosed_subset hK6c
      (fun p hp => ⟨hp.1, hp.2.1⟩)
    have himg : S q = Prod.fst '' K6 := by
      rw [hS]; ext v; constructor
      · rintro ⟨hb, h3, hc⟩
        simp only [ScalarCone, h0, if_false] at hc
        obtain ⟨z, s₁, s₂, hz, hs1, hs2, c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
        have hv : ∀ j, v j ∈ Icc (0:ℝ) 1 := by rwa [box, Set.mem_univ_pi] at hb
        have hr1 := (hv 0).2; have hw1 := (hv 1).2; have hr0 := (hv 0).1
        have hq1 := hq.2; have hq0 := hq.1
        have hqr : q * v 0 ≤ 1 := by nlinarith
        refine ⟨(v, (z, s₁, s₂)), ⟨hb, ⟨hz, ⟨hs1, by nlinarith⟩, ⟨hs2, by nlinarith⟩⟩, h3,
          c1, c2, c3, c4, c5, c6, c7, c8⟩, rfl⟩
      · rintro ⟨⟨v', z, s₁, s₂⟩, ⟨hb, hT', h3, c1, c2, c3, c4, c5, c6, c7, c8⟩, rfl⟩
        refine ⟨hb, h3, ?_⟩
        simp only [ScalarCone, h0, if_false]
        exact ⟨z, s₁, s₂, hT'.1, hT'.2.1.1, hT'.2.2.1, c1, c2, c3, c4, c5, c6, c7, c8⟩
    rw [himg]; exact (hK6.image continuous_fst).isClosed

/-! ## Program-level facts -/

section Prog
variable {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (B : Branch ι)

lemma qi_mem (hq : ProbabilityVector q) (i : ι) : q i ∈ Icc (0:ℝ) 1 := by
  refine ⟨hq.1 i, ?_⟩
  rw [← hq.2]; exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)

lemma F_closed (hq : ProbabilityVector q) : IsClosed (feasibleMoments q ε B) := by
  have h1 : IsClosed {x : MomentFamily ι | ∀ i ∈ quadraticCoords B,
      ScalarMoments (q i) (x i 0) (x i 1) (x i 2) (x i 3)} := by
    have : {x : MomentFamily ι | ∀ i ∈ quadraticCoords B,
        ScalarMoments (q i) (x i 0) (x i 1) (x i 2) (x i 3)} =
        ⋂ i ∈ quadraticCoords B, (fun x : MomentFamily ι => x i) ⁻¹' S (q i) := by
      ext x; simp [S]
    rw [this]
    exact isClosed_biInter fun i _ => (S_closed _ (qi_mem q hq i)).preimage (continuous_apply i)
  have h2 : IsClosed {x : MomentFamily ι | ∀ i, 0 ≤ x i 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have h3 : IsClosed {x : MomentFamily ι | ∑ i, x i 0 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h4 : IsClosed {x : MomentFamily ι | ∀ i, i ∉ quadraticCoords B →
      x i 1 = 0 ∧ x i 2 = 0 ∧ x i 3 = 0} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => ?_
    by_cases hi : i ∈ quadraticCoords B
    · simp [hi]
    · simp only [hi, not_false_eq_true, Set.ofPred_and]
      refine isClosed_iInter fun _ => ?_
      have hc : ∀ j : Fin 4, Continuous fun x : MomentFamily ι => x i j :=
        fun j => (continuous_apply j).comp (continuous_apply i)
      exact (isClosed_eq (hc 1) continuous_const).inter
        ((isClosed_eq (hc 2) continuous_const).inter
          (isClosed_eq (hc 3) continuous_const))
  simp only [feasibleMoments, Set.ofPred_and]
  refine h1.inter (h2.inter (h3.inter (h4.inter ?_)))
  cases B <;> exact isClosed_le continuous_const (by fun_prop)

lemma F_convex (hq : ProbabilityVector q) : Convex ℝ (feasibleMoments q ε B) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hy
  refine ⟨fun i hi => ?_, fun i => ?_, ?_, fun i hi => ?_, ?_⟩
  · have := S_convex _ (qi_mem q hq i) (hx1 i hi) (hy1 i hi) ha hb hab
    simpa [S] using this
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx2 i, hy2 i]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx3, hy3]; linarith
  · obtain ⟨a1, a2, a3⟩ := hx4 i hi
    obtain ⟨b1, b2, b3⟩ := hy4 i hi
    simp [a1, a2, a3, b1, b2, b3]
  · cases B <;>
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hx5 hy5 ⊢
      have : a*ε + b*ε = ε := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx5 ha, mul_le_mul_of_nonneg_left hy5 hb]

lemma F_sub_box (hq : ProbabilityVector q) :
    feasibleMoments q ε B ⊆ Set.univ.pi (fun _ : ι => box) := by
  intro x hx
  rw [Set.mem_univ_pi]; intro i
  obtain ⟨hx1, hx2, hx3, hx4, -⟩ := hx
  by_cases hi : i ∈ quadraticCoords B
  · exact S_sub_box _ (qi_mem q hq i) (hx1 i hi)
  · obtain ⟨a1, a2, a3⟩ := hx4 i hi
    have hle : x i 0 ≤ 1 := by
      rw [← hx3]; exact Finset.single_le_sum (fun j _ => hx2 j) (Finset.mem_univ i)
    rw [box, Set.mem_univ_pi]; intro j
    fin_cases j
    · exact ⟨hx2 i, hle⟩
    all_goals simp [a1, a2, a3]

lemma F_compact (hq : ProbabilityVector q) : IsCompact (feasibleMoments q ε B) :=
  (isCompact_univ_pi (fun _ => box_compact)).of_isClosed_subset (F_closed q ε B hq)
    (F_sub_box q ε B hq)

lemma meanCost_nonneg (hq : ProbabilityVector q) (x : MomentFamily ι)
    (hx : x ∈ feasibleMoments q ε B) : 0 ≤ meanCost q x :=
  Finset.sum_nonneg fun i _ => tc_nonneg _ _ (hq.1 i) (hx.2.1 i)

lemma w_nonneg (x : MomentFamily ι) (hx : x ∈ feasibleMoments q ε B) (i : ι)
    (hi : i ∈ quadraticCoords B) : 0 ≤ x i 1 :=
  sm_w_nonneg _ _ _ _ _ (hx.1 i hi)

lemma quadCost_nonneg (x : MomentFamily ι)
    (hx : x ∈ feasibleMoments q ε B) : 0 ≤ quadraticCost q B x :=
  Finset.sum_nonneg fun i hi => cc_nonneg _ _ (w_nonneg q ε B x hx i hi)

lemma obj_cont (hq : ProbabilityVector q) (n : ℝ) :
    ContinuousOn (objective q B n) (feasibleMoments q ε B) := by
  have hM : ContinuousOn (meanCost q) (feasibleMoments q ε B) := by
    show ContinuousOn (fun x : MomentFamily ι => ∑ i, triangularCost (q i) (x i 0)) _
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (tc_cont (q i) (hq.1 i)).comp (by fun_prop : Continuous fun x : MomentFamily ι => x i 0).continuousOn
      (fun x hx => (hx.2.1 i : 0 ≤ x i 0))
  have hC : ContinuousOn (quadraticCost q B) (feasibleMoments q ε B) := by
    show ContinuousOn (fun x : MomentFamily ι => ∑ i ∈ quadraticCoords B,
      collisionCost (q i) (x i 1)) _
    refine continuousOn_finsetSum _ fun i hi => ?_
    exact (cc_cont (q i)).comp (by fun_prop : Continuous fun x : MomentFamily ι => x i 1).continuousOn
      (fun x hx => (w_nonneg q ε B x hx i hi : 0 ≤ x i 1))
  show ContinuousOn (fun x => max (n * meanCost q x) (n^2 * quadraticCost q B x)) _
  exact ContinuousOn.sup (continuousOn_const.mul hM) (continuousOn_const.mul hC)

lemma attain (hq : ProbabilityVector q) (hne : (feasibleMoments q ε B).Nonempty) (n : ℝ) :
    ∃ x ∈ feasibleMoments q ε B, objective q B n x = programValue q ε n B ∧
      ∀ y ∈ feasibleMoments q ε B, programValue q ε n B ≤ objective q B n y := by
  obtain ⟨x, hx, hmin⟩ := (F_compact q ε B hq).exists_isMinOn hne (obj_cont q ε B hq n)
  have hl : IsLeast (objective q B n '' feasibleMoments q ε B) (objective q B n x) :=
    ⟨mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  have hv : programValue q ε n B = objective q B n x := hl.csInf_eq
  refine ⟨x, hx, hv.symm, fun y hy => ?_⟩
  rw [hv]; exact hmin hy

lemma obj_pos (hq : ProbabilityVector q) (hε : 0 < ε) (n : ℝ) (hn : 0 < n)
    (x : MomentFamily ι) (hx : x ∈ feasibleMoments q ε B) : 0 < objective q B n x := by
  by_contra hcon
  push Not at hcon
  have hC0 : quadraticCost q B x = 0 := by
    have h1 : n^2 * quadraticCost q B x ≤ 0 := le_trans (le_max_right _ _) hcon
    have h2 := quadCost_nonneg q ε B x hx
    have h3 : 0 < n^2 := by positivity
    nlinarith
  have hw : ∀ i ∈ quadraticCoords B, x i 1 = 0 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => cc_nonneg _ _
      (w_nonneg q ε B x hx j hj))).1 hC0 i hi
    have hw0 := w_nonneg q ε B x hx i hi
    unfold collisionCost at this
    rcases div_eq_zero_iff.1 this with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    · nlinarith [sq_nonneg (q i)]
  have hed : ∀ i ∈ quadraticCoords B, x i 2 = 0 ∧ x i 3 = 0 := by
    intro i hi
    have h := hx.1 i hi
    rw [hw i hi] at h
    exact sm_w_zero _ _ _ _ (qi_mem q hq i) h
  have h5 := hx.2.2.2.2
  have hs2 : ∑ i ∈ quadraticCoords B, x i 2 = 0 := Finset.sum_eq_zero (fun i hi => (hed i hi).1)
  have hs3 : ∑ i ∈ quadraticCoords B, x i 3 = 0 := Finset.sum_eq_zero (fun i hi => (hed i hi).2)
  cases B <;> simp only at h5 <;> linarith

lemma obj_scale_small (hq : ProbabilityVector q) (x : MomentFamily ι) (hx : x ∈ feasibleMoments q ε B) (n : ℝ) (hn : 0 ≤ n)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    c^2 * objective q B n x ≤ objective q B (c*n) x ∧
      objective q B (c*n) x ≤ c * objective q B n x := by
  have hM := meanCost_nonneg q ε B hq x hx
  have hC := quadCost_nonneg q ε B x hx
  unfold objective
  have hA : 0 ≤ n * meanCost q x := mul_nonneg hn hM
  have hB : 0 ≤ n^2 * quadraticCost q B x := mul_nonneg (sq_nonneg n) hC
  have hcc : c^2 ≤ c := by nlinarith
  constructor
  · rw [mul_max_of_nonneg _ _ (sq_nonneg c)]
    apply max_le_max
    · nlinarith
    · nlinarith
  · rw [mul_max_of_nonneg _ _ hc0.le]
    apply max_le_max
    · nlinarith
    · nlinarith

lemma obj_scale_large (hq : ProbabilityVector q) (x : MomentFamily ι)
    (hx : x ∈ feasibleMoments q ε B) (n : ℝ) (hn : 0 ≤ n)
    (C : ℝ) (hC1 : 1 ≤ C) :
    C * objective q B n x ≤ objective q B (C*n) x ∧
      objective q B (C*n) x ≤ C^2 * objective q B n x := by
  have hM := meanCost_nonneg q ε B hq x hx
  have hC := quadCost_nonneg q ε B x hx
  unfold objective
  have hA : 0 ≤ n * meanCost q x := mul_nonneg hn hM
  have hB : 0 ≤ n^2 * quadraticCost q B x := mul_nonneg (sq_nonneg n) hC
  have hcc : C ≤ C^2 := by nlinarith
  constructor
  · rw [mul_max_of_nonneg _ _ (by linarith)]
    apply max_le_max
    · nlinarith
    · nlinarith
  · rw [mul_max_of_nonneg _ _ (sq_nonneg C)]
    apply max_le_max
    · nlinarith
    · nlinarith

/-- generic transfer of pointwise scaling bounds to the program value -/
lemma value_scale (hq : ProbabilityVector q) (hne : (feasibleMoments q ε B).Nonempty)
    (n m lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h : ∀ x ∈ feasibleMoments q ε B, lo * objective q B n x ≤ objective q B m x ∧
      objective q B m x ≤ hi * objective q B n x) :
    lo * programValue q ε n B ≤ programValue q ε m B ∧
      programValue q ε m B ≤ hi * programValue q ε n B := by
  obtain ⟨xn, hxn, hvn, hlen⟩ := attain q ε B hq hne n
  obtain ⟨xm, hxm, hvm, hlem⟩ := attain q ε B hq hne m
  constructor
  · rw [← hvm]
    exact le_trans (mul_le_mul_of_nonneg_left (hlen xm hxm) hlo) (h xm hxm).1
  · rw [← hvn]
    exact le_trans (hlem xn hxn) (h xn hxn).2

lemma value_nonneg (hq : ProbabilityVector q) (hne : (feasibleMoments q ε B).Nonempty)
    (n : ℝ) (hn : 0 ≤ n) : 0 ≤ programValue q ε n B := by
  obtain ⟨x, hx, hv, -⟩ := attain q ε B hq hne n
  rw [← hv]; unfold objective
  exact le_trans (mul_nonneg hn (meanCost_nonneg q ε B hq x hx)) (le_max_left _ _)

lemma value_cont (hq : ProbabilityVector q) (hne : (feasibleMoments q ε B).Nonempty) :
    ContinuousOn (fun n => programValue q ε n B) (Ioi 0) := by
  intro n₀ hn₀
  simp only [mem_Ioi] at hn₀
  apply ContinuousAt.continuousWithinAt
  set V0 := programValue q ε n₀ B
  have hV0 : 0 ≤ V0 := value_nonneg q ε B hq hne n₀ hn₀.le
  have hb : ∀ n, 0 < n →
      min (n/n₀) ((n/n₀)^2) * V0 ≤ programValue q ε n B ∧
        programValue q ε n B ≤ max (n/n₀) ((n/n₀)^2) * V0 := by
    intro n hn
    set t := n/n₀ with ht
    have htpos : 0 < t := div_pos hn hn₀
    have hnt : n = t * n₀ := by rw [ht]; field_simp
    rw [hnt]
    rcases le_total t 1 with h1 | h1
    · have hmin : min t (t^2) = t^2 := min_eq_right (by nlinarith)
      have hmax : max t (t^2) = t := max_eq_left (by nlinarith)
      rw [hmin, hmax]
      exact value_scale q ε B hq hne n₀ (t*n₀) (t^2) t (sq_nonneg _) htpos.le
        (fun x hx => obj_scale_small q ε B hq x hx n₀ hn₀.le t htpos h1)
    · have hmin : min t (t^2) = t := min_eq_left (by nlinarith)
      have hmax : max t (t^2) = t^2 := max_eq_right (by nlinarith)
      rw [hmin, hmax]
      exact value_scale q ε B hq hne n₀ (t*n₀) t (t^2) htpos.le (sq_nonneg _)
        (fun x hx => obj_scale_large q ε B hq x hx n₀ hn₀.le t h1)
  have hev : ∀ᶠ n in nhds n₀, 0 < n := Ioi_mem_nhds hn₀
  have hL : Filter.Tendsto (fun n => min (n/n₀) ((n/n₀)^2) * V0) (nhds n₀) (nhds V0) := by
    have : Continuous (fun n => min (n/n₀) ((n/n₀)^2) * V0) := by fun_prop
    have h := this.tendsto n₀
    simpa [div_self hn₀.ne'] using h
  have hU : Filter.Tendsto (fun n => max (n/n₀) ((n/n₀)^2) * V0) (nhds n₀) (nhds V0) := by
    have : Continuous (fun n => max (n/n₀) ((n/n₀)^2) * V0) := by fun_prop
    have h := this.tendsto n₀
    simpa [div_self hn₀.ne'] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (hev.mono fun n hn => (hb n hn).1) (hev.mono fun n hn => (hb n hn).2)

lemma value_pos (hq : ProbabilityVector q) (hne : (feasibleMoments q ε B).Nonempty)
    (hε : 0 < ε) (n : ℝ) (hn : 0 < n) : 0 < programValue q ε n B := by
  obtain ⟨x, hx, hv, -⟩ := attain q ε B hq hne n
  rw [← hv]; exact obj_pos q ε B hq hε n hn x hx

lemma det_mem (hq : ProbabilityVector q) (p : ι → ℝ) (hp : ProbabilityVector p)
    (hrad : match B with
      | .excess _ => ε ≤ ∑ i ∈ quadraticCoords B, max (p i - q i) 0
      | _ => ε ≤ ∑ i ∈ quadraticCoords B, max (q i - p i) 0) :
    deterministicTuple q p B ∈ feasibleMoments q ε B := by
  refine ⟨fun i hi => ?_, fun i => ?_, ?_, fun i hi => ?_, ?_⟩
  · simp only [deterministicTuple, hi, if_true]
    simpa using sm_dirac (q i) (p i) (qi_mem p hp i)
  · simpa [deterministicTuple] using hp.1 i
  · simpa [deterministicTuple] using hp.2
  · simp [deterministicTuple, hi]
  · cases B <;>
    · simp only at hrad ⊢
      refine le_trans hrad (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
      simp [deterministicTuple, hi]

lemma tv_eq_deficit (p : ι → ℝ) (hp : ProbabilityVector p) (hq : ProbabilityVector q) :
    FoundationsRL.GeneralDM.totalVariationDiscrete p q = ∑ i, max (q i - p i) 0 := by
  unfold FoundationsRL.GeneralDM.totalVariationDiscrete
  have hpt : ∀ i, |p i - q i| = 2 * max (q i - p i) 0 + (p i - q i) := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hp.2, hq.2]; ring

end Prog

/-! ## Root -/

lemma root_of_branch {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι)
    (B : Branch ι) (hq : ProbabilityVector q) (hε : 0 < ε) (h1 : q i₀ ≠ 1)
    (hne : (feasibleMoments q ε B).Nonempty)
    (hf : ∀ n, functional q ε n i₀ = programValue q ε n B) :
    IsLeast (rootSet q ε i₀) (sampleRoot q ε i₀) ∧ 0 < sampleRoot q ε i₀ := by
  have hR : sampleRoot q ε i₀ = sInf (rootSet q ε i₀) := by simp [sampleRoot, h1]
  have hset : rootSet q ε i₀ = Ici (1/ε) ∩ (fun n => programValue q ε n B) ⁻¹' Ici 1 := by
    ext n; simp [rootSet, hf]
  set n₁ := 1/ε with hn₁
  have hn₁pos : 0 < n₁ := by positivity
  have hV1 := value_pos q ε B hq hne hε n₁ hn₁pos
  set C := max 1 (1/programValue q ε n₁ B)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hne' : (rootSet q ε i₀).Nonempty := by
    refine ⟨C * n₁, ?_⟩
    rw [hset]
    refine ⟨?_, ?_⟩
    · simp only [mem_Ici]; nlinarith
    · simp only [mem_preimage, mem_Ici]
      have := (value_scale q ε B hq hne n₁ (C*n₁) C (C^2) (by linarith) (sq_nonneg _)
        (fun x hx => obj_scale_large q ε B hq x hx n₁ hn₁pos.le C hC1)).1
      have h2 : 1 ≤ C * programValue q ε n₁ B := by
        have : 1/programValue q ε n₁ B ≤ C := le_max_right _ _
        rw [div_le_iff₀ hV1] at this; linarith
      linarith
  have hbdd : BddBelow (rootSet q ε i₀) := ⟨n₁, fun n hn => by rw [hset] at hn; exact hn.1⟩
  have hcl : IsClosed (rootSet q ε i₀) := by
    rw [hset]
    exact ((value_cont q ε B hq hne).mono (fun n hn => by
      simp only [mem_Ici] at hn; simp only [mem_Ioi]; linarith)).preimage_isClosed_of_isClosed
      isClosed_Ici isClosed_Ici
  rw [hR]
  refine ⟨⟨hcl.csInf_mem hne' hbdd, fun n hn => csInf_le hbdd hn⟩, ?_⟩
  refine lt_of_lt_of_le hn₁pos (le_csInf hne' fun n hn => ?_)
  rw [hset] at hn; exact hn.1

end EQ3
end IdentityTesting39.ExactRadius

open IdentityTesting39.ExactRadius IdentityTesting39.ExactRadius.EQ3 in
theorem solution :
    (∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 →
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (triangularCost q) ∧
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (collisionCost q)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (B : Branch ι),
      ProbabilityVector q → StrictRadius q ε → InRegime q B → (feasibleMoments q ε B).Nonempty →
      IsCompact (feasibleMoments q ε B) ∧ Convex ℝ (feasibleMoments q ε B) ∧
      ContinuousOn (fun n => programValue q ε n B) (Set.Ioi (0 : ℝ)) ∧
      ∀ n : ℝ, 0 < n →
        (∃ x ∈ feasibleMoments q ε B, objective q B n x = programValue q ε n B) ∧
        0 < programValue q ε n B ∧
        (∀ c : ℝ, 0 < c → c ≤ 1 →
          c^2*programValue q ε n B ≤ programValue q ε (c*n) B ∧
          programValue q ε (c*n) B ≤ c*programValue q ε n B) ∧
        (∀ C : ℝ, 1 ≤ C →
          C*programValue q ε n B ≤ programValue q ε (C*n) B ∧
          programValue q ε (C*n) B ≤ C^2*programValue q ε n B)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ → q i₀ < 1 →
      IsLeast (rootSet q ε i₀) (sampleRoot q ε i₀) ∧ 0 < sampleRoot q ε i₀) := by
  refine ⟨fun q hq => ⟨tc_convex q hq.1, cc_convex q⟩, ?_, ?_⟩
  · intro ι _ _ q ε B hq hε _ hne
    refine ⟨F_compact q ε B hq, F_convex q ε B hq, value_cont q ε B hq hne, fun n hn => ?_⟩
    obtain ⟨x, hx, hv, -⟩ := attain q ε B hq hne n
    refine ⟨⟨x, hx, hv⟩, value_pos q ε B hq hne hε.1 n hn, fun c hc0 hc1 => ?_, fun C hC => ?_⟩
    · exact value_scale q ε B hq hne n (c*n) (c^2) c (sq_nonneg _) hc0.le
        (fun x hx => obj_scale_small q ε B hq x hx n hn.le c hc0 hc1)
    · exact value_scale q ε B hq hne n (C*n) C (C^2) (by linarith) (sq_nonneg _)
        (fun x hx => obj_scale_large q ε B hq x hx n hn.le C hC)
  · intro ι _ _ q ε i₀ hq hε hL h1
    obtain ⟨p, hp, hTV⟩ := hε.2
    by_cases h8 : q i₀ < 1/8
    · refine root_of_branch q ε i₀ .all hq hε.1 h1.ne ⟨_, det_mem q ε .all hq p hp ?_⟩
        (fun n => by unfold functional; rw [if_pos h8])
      show ε ≤ ∑ i ∈ Finset.univ, max (q i - p i) 0
      rw [← tv_eq_deficit q p hp hq]; exact hTV.le
    · have hf : ∀ n, functional q ε n i₀ = programValue q ε n (.excess i₀) :=
        fun n => by unfold functional; rw [if_neg h8]
      rcases (eq_7_tv_branches p q i₀ hp hq).2.2 ε hTV with hA | hB
      · exact root_of_branch q ε i₀ (.excess i₀) hq hε.1 h1.ne
          ⟨_, det_mem q ε (.excess i₀) hq p hp hA.le⟩ hf
      · -- a tail label j exists; use the vertex at j
        have hne : (Finset.univ.erase i₀).Nonempty := by
          by_contra hcon
          rw [Finset.not_nonempty_iff_eq_empty] at hcon
          rw [hcon, Finset.sum_empty] at hB; linarith [hε.1]
        obtain ⟨j, hj⟩ := hne
        have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
        let p' : ι → ℝ := fun i => if i = j then 1 else 0
        have hp' : ProbabilityVector p' := by
          refine ⟨fun i => by simp only [p']; split_ifs <;> norm_num, ?_⟩
          simp [p']
        have htail : ∑ i ∈ Finset.univ.erase i₀, q i = 1 - q i₀ := by
          rw [← hq.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; ring
        have hle : ∑ i ∈ Finset.univ.erase i₀, max (q i - p i) 0 ≤
            ∑ i ∈ Finset.univ.erase i₀, q i :=
          Finset.sum_le_sum fun i _ => max_le (by linarith [hp.1 i]) (hq.1 i)
        have hj1 : max (p' j - q j) 0 ≤ ∑ i ∈ Finset.univ.erase i₀, max (p' i - q i) 0 :=
          Finset.single_le_sum (f := fun i => max (p' i - q i) 0)
            (fun i _ => le_max_right _ _) hj
        have hpj : p' j = 1 := by simp [p']
        rw [hpj] at hj1
        have hqj := hL j
        refine root_of_branch q ε i₀ (.excess i₀) hq hε.1 h1.ne
          ⟨_, det_mem q ε (.excess i₀) hq p' hp' ?_⟩ hf
        show ε ≤ ∑ i ∈ Finset.univ.erase i₀, max (p' i - q i) 0
        have := le_max_left (1 - q j) 0
        linarith
