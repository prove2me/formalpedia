-- Prove2me | solution 1 for FuchsVdGraaf.proposition_5_45
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:19:25.513119+00:00
-- url     : https://prove2.me/submissions/612aa7a2-ac78-44ba-9050-d9163ef4f42d

import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_3b.hex_bf.Def_FuchsVdGraaf_IsProbDist
import Definitions.hex_cd.hex_1e.Def_FuchsVdGraaf_bhattacharyya
import Definitions.hex_d7.hex_38.Def_FuchsVdGraaf_shannonDist
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCF
open Real Set

noncomputable def g (r : ℝ) : ℝ := Real.binEntropy (1/2 - 1/2 * Real.sqrt (1 - r^2))

noncomputable def L (s : ℝ) : ℝ := Real.log (1+s) - Real.log (1-s)

theorem L_deriv (s : ℝ) (h1 : -1 < s) (h2 : s < 1) : HasDerivAt L (2/(1-s^2)) s := by
  have a : HasDerivAt (fun s : ℝ => Real.log (1+s)) (1/(1+s)) s :=
    ((hasDerivAt_id s).const_add 1).log (by simp only [id]; linarith)
  have b : HasDerivAt (fun s : ℝ => Real.log (1-s)) (-1/(1-s)) s :=
    ((hasDerivAt_id s).const_sub 1).log (by simp only [id]; linarith)
  have c : HasDerivAt L (1/(1+s) - -1/(1-s)) s := a.sub b
  have e : 1/(1+s) - -1/(1-s) = 2/(1-s^2) := by
    have x : (1+s) ≠ 0 := by linarith
    have y : (1-s) ≠ 0 := by linarith
    have z : (1-s^2) ≠ 0 := by
      have : 1 - s^2 = (1-s)*(1+s) := by ring
      rw [this]; exact mul_ne_zero y x
    field_simp
    ring
  rwa [e] at c

theorem L_ge (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1) : 2 * s ≤ L s := by
  have mono : MonotoneOn (fun t => L t - 2*t) (Ico 0 1) := by
    have d : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt (fun t => L t - 2*t) (2/(1-t^2) - 2) t := by
      intro t ht
      have a := L_deriv t (by linarith [ht.1]) ht.2
      have b : HasDerivAt (fun t : ℝ => 2*t) 2 t := by simpa using (hasDerivAt_id t).const_mul (2:ℝ)
      exact a.sub b
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) (f' := fun t => 2/(1-t^2) - 2)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt) (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    have m := interior_subset ht
    have a : 0 < 1 - t^2 := by nlinarith [m.1, m.2]
    have : 2 ≤ 2/(1-t^2) := by
      rw [le_div_iff₀ a]; nlinarith [sq_nonneg t]
    linarith
  have h := mono (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl, one_pos⟩) ⟨h0, h1⟩ h0
  have z : L 0 = 0 := by unfold L; simp
  simp only [z, mul_zero, sub_zero] at h
  linarith

theorem g_cont : Continuous g := by
  unfold g
  exact Real.binEntropy_continuous.comp (by fun_prop)

theorem s_mem (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : 0 < Real.sqrt (1 - r^2) ∧ Real.sqrt (1 - r^2) < 1 := by
  have a : 0 < 1 - r^2 := by nlinarith
  refine ⟨Real.sqrt_pos.2 a, ?_⟩
  rw [Real.sqrt_lt' one_pos]; nlinarith

theorem s_deriv (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : HasDerivAt (fun r => Real.sqrt (1 - r^2)) (-r / Real.sqrt (1 - r^2)) r := by
  have a : 0 < 1 - r^2 := by nlinarith
  have b : HasDerivAt (fun r : ℝ => 1 - r^2) (-(2*r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub 1
  have c := b.sqrt a.ne'
  have e : -(2*r) / (2 * Real.sqrt (1 - r^2)) = -r / Real.sqrt (1 - r^2) := by
    have : Real.sqrt (1 - r^2) ≠ 0 := (Real.sqrt_pos.2 a).ne'
    field_simp
  rwa [e] at c

theorem g_deriv (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt g (r * L (Real.sqrt (1 - r^2)) / (2 * Real.sqrt (1 - r^2))) r := by
  obtain ⟨s0, s1⟩ := s_mem r h0 h1
  set s := Real.sqrt (1 - r^2) with hs
  have inner : HasDerivAt (fun r => 1/2 - 1/2 * Real.sqrt (1 - r^2)) (-(1/2 * (-r / s))) r :=
    ((s_deriv r h0 h1).const_mul (1/2)).const_sub (1/2)
  have p0 : (1/2 - 1/2 * s) ≠ 0 := by linarith
  have p1 : (1/2 - 1/2 * s) ≠ 1 := by linarith
  have outer := Real.hasDerivAt_binEntropy p0 p1
  have c := outer.comp r inner
  have lg : Real.log (1 - (1/2 - 1/2 * s)) - Real.log (1/2 - 1/2 * s) = L s := by
    unfold L
    have a : 1 - (1/2 - 1/2 * s) = (1+s)/2 := by ring
    have b : 1/2 - 1/2 * s = (1-s)/2 := by ring
    have x : (1+s) ≠ 0 := by linarith
    have y : (1-s) ≠ 0 := by linarith
    rw [a, b, Real.log_div x two_ne_zero, Real.log_div y two_ne_zero]; ring
  rw [lg] at c
  have e : L s * -(1/2 * (-r / s)) = r * L s / (2 * s) := by
    field_simp
  rw [e] at c
  exact c

theorem g_convex01 : ConvexOn ℝ (Icc 0 1) g := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) g_cont.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun r hr => (g_deriv r hr.1 hr.2).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  have eq : EqOn (deriv g) (fun r => r * L (Real.sqrt (1 - r^2)) / (2 * Real.sqrt (1 - r^2))) (Ioo 0 1) :=
    fun r hr => (g_deriv r hr.1 hr.2).deriv
  refine MonotoneOn.congr ?_ eq.symm
  have d : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt (fun r => r * L (Real.sqrt (1 - r^2)) / (2 * Real.sqrt (1 - r^2)))
      ((L (Real.sqrt (1 - r^2)) - 2 * Real.sqrt (1 - r^2)) / (2 * (Real.sqrt (1 - r^2))^3)) r := by
    intro r hr
    obtain ⟨s0, s1⟩ := s_mem r hr.1 hr.2
    have sd := s_deriv r hr.1 hr.2
    have Ld := (L_deriv _ (by linarith) s1).comp r sd
    have num := (hasDerivAt_id r).mul Ld
    have den := sd.const_mul (2:ℝ)
    have q := num.div den (mul_ne_zero two_ne_zero s0.ne')
    have sq : (Real.sqrt (1 - r^2))^2 = 1 - r^2 := Real.sq_sqrt (by nlinarith [hr.1, hr.2])
    refine q.congr_deriv ?_
    simp only [id, Function.comp, one_mul, Pi.mul_apply]
    set s := Real.sqrt (1 - r^2) with hs
    set l := L s with hl
    have r2 : r^2 = 1 - s^2 := by linarith
    have r0 : r ≠ 0 := hr.1.ne'
    have s0' : s ≠ 0 := s0.ne'
    have one : 1 - s^2 = r^2 := r2.symm
    rw [one]
    field_simp
    rw [r2]; ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (f' := fun r => (L (Real.sqrt (1 - r^2)) - 2 * Real.sqrt (1 - r^2)) / (2 * (Real.sqrt (1 - r^2))^3))
    (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => (d r (interior_subset hr)).hasDerivWithinAt) (fun r hr => ?_)
  obtain ⟨s0, s1⟩ := s_mem r (interior_subset hr).1 (interior_subset hr).2
  have := L_ge _ s0.le s1
  exact div_nonneg (by linarith) (by positivity)

theorem g_zero : g 0 = 0 := by
  unfold g
  rw [show (1:ℝ) - 0^2 = 1 by ring, Real.sqrt_one, show (1:ℝ)/2 - 1/2 * 1 = 0 by ring, Real.binEntropy_zero]

theorem g_one : g 1 = Real.log 2 := by
  unfold g
  rw [show (1:ℝ) - 1^2 = 0 by ring, Real.sqrt_zero, mul_zero, sub_zero, show (1:ℝ)/2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

theorem g_le (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) : g r ≤ r * Real.log 2 := by
  have c := g_convex01.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩) (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    (sub_nonneg.2 h.2) h.1 (sub_add_cancel 1 r)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, g_zero, g_one] at c
  exact c

theorem g_nonneg (r : ℝ) (h : r ∈ Icc (0:ℝ) 1) : 0 ≤ g r := by
  unfold g
  have a : Real.sqrt (1 - r^2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [h.1]
  have b := Real.sqrt_nonneg (1 - r^2)
  exact Real.binEntropy_nonneg (by linarith) (by linarith)

theorem g_mono : MonotoneOn g (Icc 0 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with h | h
  · rw [h]
  have b0 : 0 < b := lt_of_le_of_lt ha.1 h
  have c := g_convex01.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hb
    (show 0 ≤ 1 - a/b by rw [sub_nonneg, div_le_one b0]; exact hab) (div_nonneg ha.1 b0.le) (sub_add_cancel 1 (a/b))
  simp only [smul_eq_mul, mul_zero, zero_add, g_zero] at c
  rw [div_mul_cancel₀ a b0.ne'] at c
  refine c.trans ?_
  exact mul_le_of_le_one_left (g_nonneg b hb) (by rw [div_le_one b0]; exact hab)

theorem H2_eq (x : ℝ) : WildeQIT.binaryEntropy x = Real.binEntropy x / Real.log 2 := by
  unfold WildeQIT.binaryEntropy Real.binEntropy Real.logb
  rw [Real.log_inv, Real.log_inv]; ring

/-- The binary entropy is g evaluated at 2 sqrt(x(1-x)). -/
theorem H_g (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) : g (2 * Real.sqrt (x * (1-x))) = Real.binEntropy x ∧ 2 * Real.sqrt (x * (1-x)) ∈ Icc (0:ℝ) 1 := by
  have p : 0 ≤ x * (1-x) := mul_nonneg h.1 (sub_nonneg.2 h.2)
  have sq : (2 * Real.sqrt (x * (1-x)))^2 = 4 * (x*(1-x)) := by
    rw [mul_pow, Real.sq_sqrt p]; ring
  have e : 1 - (2 * Real.sqrt (x * (1-x)))^2 = (1 - 2*x)^2 := by rw [sq]; ring
  constructor
  · unfold g
    rw [e, Real.sqrt_sq_eq_abs]
    rcases le_total x (1/2) with c | c
    · rw [abs_of_nonneg (by linarith)]; congr 1; ring
    · rw [abs_of_nonpos (by linarith), show 1/2 - 1/2 * -(1 - 2*x) = 1 - x by ring, Real.binEntropy_one_sub]
  · refine ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
    have : (2 * Real.sqrt (x * (1-x)))^2 ≤ 1 := by rw [sq]; nlinarith [sq_nonneg (1 - 2*x)]
    nlinarith [Real.sqrt_nonneg (x * (1-x))]

theorem eq82 (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) : 2 * min x (1-x) ≤ WildeQIT.binaryEntropy x ∧ WildeQIT.binaryEntropy x ≤ 2 * Real.sqrt (x * (1-x)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [H2_eq]
  constructor
  · rw [le_div_iff₀ l2]
    -- concavity on [0, 1/2]
    have low : ∀ y ∈ Icc (0:ℝ) (1/2), 2 * y * Real.log 2 ≤ Real.binEntropy y := by
      intro y hy
      have c := Real.strictConcave_binEntropy.concaveOn.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
        (show (2⁻¹:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) (show 0 ≤ 1 - 2*y by linarith [hy.2]) (show 0 ≤ 2*y by linarith [hy.1]) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero, Real.binEntropy_two_inv] at c
      rwa [show 2 * y * 2⁻¹ = y by ring] at c
    rcases le_total x (1/2) with c | c
    · rw [min_eq_left (by linarith)]; exact low x ⟨h.1, c⟩
    · rw [min_eq_right (by linarith), ← Real.binEntropy_one_sub]
      exact low (1-x) ⟨by linarith [h.2], by linarith⟩
  · rw [div_le_iff₀ l2]
    obtain ⟨a, b⟩ := H_g x h
    rw [← a]
    exact g_le _ b

/-- Per-outcome decomposition of the Shannon distinguishability. -/
theorem decomp {X : Type} [Fintype X] (p0 p1 : X → ℝ) (h0 : FuchsVdGraaf.IsProbDist p0) (h1 : FuchsVdGraaf.IsProbDist p1) :
    ∃ w r : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ (∀ x, r x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, p0 x = 2 * w x * r x) ∧ (∀ x, p1 x = 2 * w x * (1 - r x)) := by
  set w : X → ℝ := fun x => (p0 x + p1 x)/2 with hw
  set r : X → ℝ := fun x => if p0 x + p1 x = 0 then 0 else p0 x / (p0 x + p1 x) with hr
  have wn : ∀ x, 0 ≤ w x := fun x => by simp only [hw]; have := h0.1 x; have := h1.1 x; linarith
  have zero : ∀ x, p0 x + p1 x = 0 → p0 x = 0 ∧ p1 x = 0 := by
    intro x h
    have := h0.1 x; have := h1.1 x
    constructor <;> linarith
  refine ⟨w, r, wn, ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [hw, ← Finset.sum_div, Finset.sum_add_distrib, h0.2, h1.2]; norm_num
  · simp only [hr]
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    have pos : 0 < p0 x + p1 x := lt_of_le_of_ne (add_nonneg (h0.1 x) (h1.1 x)) (Ne.symm h)
    refine ⟨div_nonneg (h0.1 x) pos.le, ?_⟩
    rw [div_le_one pos]; linarith [h1.1 x]
  · simp only [hw, hr]
    split_ifs with h
    · rw [(zero x h).1, mul_zero]
    field_simp
  · simp only [hw, hr]
    split_ifs with h
    · rw [(zero x h).2, (zero x h).1]; ring
    field_simp
    ring

theorem dist_eq {X : Type} [Fintype X] (p0 p1 : X → ℝ) (w r : X → ℝ) (wn : ∀ x, 0 ≤ w x) (ws : ∑ x, w x = 1) (rm : ∀ x, r x ∈ Icc (0:ℝ) 1)
    (e0 : ∀ x, p0 x = 2 * w x * r x) (e1 : ∀ x, p1 x = 2 * w x * (1 - r x)) :
    FuchsVdGraaf.shannonDist p0 p1 = 1 - ∑ x, w x * (Real.binEntropy (r x) / Real.log 2) := by
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have ent : ∀ q : X → ℝ, FuchsVdGraaf.entropy q = (∑ x, Real.negMulLog (q x)) / Real.log 2 := by
    intro q
    unfold FuchsVdGraaf.entropy
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ => by unfold Real.negMulLog Real.logb; ring)
  have per : ∀ x, Real.negMulLog ((p0 x + p1 x)/2) - (Real.negMulLog (p0 x) + Real.negMulLog (p1 x))/2
      = w x * Real.log 2 - w x * Real.binEntropy (r x) := by
    intro x
    have m : (p0 x + p1 x)/2 = w x := by rw [e0, e1]; ring
    rw [m, e0, e1, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have a1 := Real.negMulLog_mul (2 * w x) (r x)
    have a2 := Real.negMulLog_mul (2 * w x) (1 - r x)
    have two : Real.negMulLog (2 * w x) = 2 * Real.negMulLog (w x) - 2 * w x * Real.log 2 := by
      rw [Real.negMulLog_mul]
      unfold Real.negMulLog; ring
    rw [a1, a2, two]; ring
  unfold FuchsVdGraaf.shannonDist
  rw [ent, ent, ent]
  have : (∑ x, Real.negMulLog ((p0 x + p1 x)/2)) - ((∑ x, Real.negMulLog (p0 x)) + ∑ x, Real.negMulLog (p1 x))/2
      = Real.log 2 - ∑ x, w x * Real.binEntropy (r x) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun x _ => per x),
      Finset.sum_sub_distrib, ← Finset.sum_mul, ws, one_mul]
  have f : ∑ x, w x * (Real.binEntropy (r x) / Real.log 2) = (∑ x, w x * Real.binEntropy (r x)) / Real.log 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [f]
  field_simp
  field_simp at this
  linarith

end WCF
end

namespace FuchsVdGraaf

/-- Fuchs and van de Graaf, arXiv:quant-ph/9712042v2, Proposition 5, eq. (45), p.17, **as
corrected**: for probability distributions `p₀`, `p₁` on a finite set,
`1 − B(p₀, p₁) ≤ SD(p₀, p₁) ≤ 1 − H₂(½ − ½ √(1 − B(p₀, p₁)²))`.

**Correction.** The printed (45) reads `√(1 − B(p₀, p₁))` without the square. The paper's own
proof ends at (72), p.19, with `√(1 − (B(p₀, p₁))²)`, and the printed form is false:
`p₀ = (1, 0)`, `p₁ = (½, ½)` give `B = 1/√2`, `SD = 0.3113…`, while the printed right side is
`1 − H₂(½ − ½√(1 − 1/√2)) = 0.2230…`. With the square the bound is `0.3991…`.

**Formalization Note.** `H₂` is `WildeQIT.binaryEntropy` (bits); `SD` is `shannonDist`. -/
theorem _root_.solution {X : Type} [Fintype X] (p0 p1 : X → ℝ)
    (hp0 : IsProbDist p0) (hp1 : IsProbDist p1) :
    1 - bhattacharyya p0 p1 ≤ shannonDist p0 p1 ∧
      shannonDist p0 p1 ≤ 1 - WildeQIT.binaryEntropy
        (1 / 2 - 1 / 2 * Real.sqrt (1 - bhattacharyya p0 p1 ^ 2))  := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨w, r, wn, ws, rm, e0, e1⟩ := WCF.decomp p0 p1 hp0 hp1
  rw [WCF.dist_eq p0 p1 w r wn ws rm e0 e1]
  have bh : FuchsVdGraaf.bhattacharyya p0 p1 = ∑ x, w x * (2 * Real.sqrt (r x * (1 - r x))) := by
    unfold FuchsVdGraaf.bhattacharyya
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : p0 x * p1 x = (2 * w x)^2 * (r x * (1 - r x)) := by rw [e0, e1]; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two (wn x))]
    ring
  constructor
  · have : ∑ x, w x * (Real.binEntropy (r x) / Real.log 2) ≤ FuchsVdGraaf.bhattacharyya p0 p1 := by
      rw [bh]
      refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (wn x))
      have h := (WCF.eq82 (r x) (rm x)).2
      rwa [WCF.H2_eq] at h
    linarith
  · have J := WCF.g_convex01.map_sum_le (t := Finset.univ) (w := w)
      (p := fun x => 2 * Real.sqrt (r x * (1 - r x))) (fun x _ => wn x) ws (fun x _ => (WCF.H_g (r x) (rm x)).2)
    simp only [smul_eq_mul] at J
    rw [← bh] at J
    have : WildeQIT.binaryEntropy (1 / 2 - 1 / 2 * Real.sqrt (1 - FuchsVdGraaf.bhattacharyya p0 p1 ^ 2))
        ≤ ∑ x, w x * (Real.binEntropy (r x) / Real.log 2) := by
      rw [WCF.H2_eq]
      have f : ∑ x, w x * (Real.binEntropy (r x) / Real.log 2) = (∑ x, w x * WCF.g (2 * Real.sqrt (r x * (1 - r x)))) / Real.log 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun x _ => by rw [(WCF.H_g (r x) (rm x)).1]; ring)
      rw [f]; exact div_le_div_of_nonneg_right J l2.le
    linarith


end FuchsVdGraaf

