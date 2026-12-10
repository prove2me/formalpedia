-- Prove2me | solution 1 for Mata2024.proposition4_3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:12:39.007474+00:00
-- url     : https://prove2.me/submissions/2156dac5-9544-4c19-a0de-014f182c2af7

import Theorems.hex_18.hex_06.Thm_Mata2024_hat_properties
import Theorems.hex_85.hex_95.Thm_Mata2024_Bridges_affineConcave
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

private theorem affineGrowth {E : Type} (f : ℝ → E → ℝ) (i : E) (β : ℝ)
    (hc : ContinuousOn (fun x => f x i) (Ici 0))
    (C : ℝ) (hC : ∀ x ≥ 0, |f x i| ≤ C*(1+x)) :
    Continuous (fun x => affineExtend β f x i) ∧
      ∀ x, |affineExtend β f x i| ≤ (max C 0 + |β|)*(1+|x|) := by
  have HC : 0 ≤ C := by simpa using (abs_nonneg (f 0 i)).trans (hC 0 le_rfl)
  have he (x : ℝ) : affineExtend β f x i = f (max 0 x) i + β * min x 0 := by
    by_cases h : x ≤ 0
    · simp [affineExtend,h,max_eq_left h,min_eq_left h,add_comm]
    · have h' : 0 ≤ x := (lt_of_not_ge h).le
      simp [affineExtend,h,max_eq_right h',min_eq_right h']
  refine ⟨?_,?_⟩
  · have h₁ : Continuous (fun x => f (max 0 x) i) :=
      hc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have h₂ : Continuous (fun x : ℝ => β * min x 0) :=
      continuous_const.mul (continuous_id.min continuous_const)
    apply Continuous.congr (h₁.add h₂)
    intro x
    exact (he x).symm
  · intro x
    rw [he,max_eq_left HC]
    have hm : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
    have hn : |min x 0| ≤ |x| := by
      by_cases h : x ≤ 0
      · simp [min_eq_left h]
      · simp [min_eq_right (lt_of_not_ge h).le]
    calc
      _ ≤ |f (max 0 x) i| + |β * min x 0| := abs_add_le _ _
      _ ≤ C*(1+|x|) + |β| * |x| := by
        rw [abs_mul]
        exact add_le_add ((hC _ (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left (by linarith) HC))
          (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
      _ ≤ (C+|β|)*(1+|x|) := by nlinarith [abs_nonneg β]

private theorem convolutionGrowth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (g : ℝ → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, |g y| ≤ C*(1+|y|)) :
    ∀ x, Integrable (fun z => g (x+z)) μ := by
  have hz : Integrable (fun z : ℝ => |z|) μ := hμ.abs
  let A (x z : ℝ) := C*(1+|x|+|z|)
  have hAi (x : ℝ) : Integrable (A x) μ :=
    ((integrable_const (1+|x|)).add hz).const_mul C
  have hbound (x z : ℝ) : |g (x+z)| ≤ A x z :=
    (hG _).trans (mul_le_mul_of_nonneg_left (by linarith [abs_add_le x z]) hC)
  have hm (x : ℝ) : Continuous (fun z => g (x+z)) := hg.comp (continuous_const.add continuous_id)
  have hi (x : ℝ) : Integrable (fun z => g (x+z)) μ :=
    (hAi x).mono' (hm x).aestronglyMeasurable (ae_of_all _ (fun z => by simpa [Real.norm_eq_abs] using hbound x z))
  exact hi


theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (f : ℝ → E → ℝ) (hf : Bspace f) :
  (∀ i, ConcaveOn ℝ (Ici 0) (fun x => f x i) ∧
      (∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y i-f x i ∧ f y i-f x i ≤ β*(y-x)) ∧
      ∃ l ∈ Icc (0 : ℝ) 1, Tendsto (rightSlope (fun x => f x i)) atTop (𝓝 l)) →
    Dspace S β f := by
  classical
  intro hF
  let I (i : E) := Finset.univ.filter (fun j : E => j ≠ i)
  let c (i j : E) := S.rate i j / exitRate S i
  have hpos (i j : E) (hj : j ∈ I i) : 0 ≤ c i j :=
    div_nonneg (((hS.1.2.2.1 i).2.2.2.2 j (Finset.mem_filter.mp hj).2.symm).1)
      ((hS.1.2.2.1 i).2.2.2.1.le)
  have hcSum (i : E) : ∑ j ∈ I i,c i j = 1 := by
    dsimp [c]
    rw [← Finset.sum_div]
    exact div_self ((hS.1.2.2.1 i).2.2.2.1.ne')
  have Hi (i j : E) (hj : j ∈ I i) (x : ℝ) :
      Integrable (fun z => affineExtend β f (x+z) j) (S.jumpLaw i j) := by
    have hij := (Finset.mem_filter.mp hj).2.symm
    letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.1.2.2.1 i).2.2.2.2 j hij).2
    obtain ⟨C,hC⟩ := (hf j).2
    obtain ⟨hc,hG⟩ := affineGrowth f j β (hf j).1 C hC
    exact convolutionGrowth (S.jumpLaw i j) (hS.2.2 i j hij) _ hc _ (by positivity) hG x
  have hA (j : E) : ConcaveOn ℝ univ (fun x => affineExtend β f x j) ∧
      ∀ x y, x ≤ y → 0 ≤ affineExtend β f y j-affineExtend β f x j ∧
        affineExtend β f y j-affineExtend β f x j ≤ β*(y-x) :=
    Mata2024.Bridges.affineConcave (fun x => f x j) β (zero_lt_one.trans hβ).le (hF j).1 (hF j).2.1
  refine ⟨hf,?_⟩
  intro i
  have hC : ConcaveOn ℝ (Ici 0) (fun x => hat S β f x i) := by
    refine ⟨convex_Ici _,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [hat,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    change a*(c i j*_)+b*(c i j*_) ≤ c i j*_
    rw [mul_left_comm a,mul_left_comm b,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (hpos i j hj)
    rw [←integral_const_mul,←integral_const_mul,
      ←integral_add ((Hi i j hj x).const_mul a) ((Hi i j hj y).const_mul b)]
    apply integral_mono (((Hi i j hj x).const_mul a).add ((Hi i j hj y).const_mul b)) (Hi i j hj _)
    intro z
    have H := (hA j).1.2 (mem_univ (x+z)) (mem_univ (y+z)) ha hb hab
    simp only [smul_eq_mul] at H
    have HZ := congrArg (fun c : ℝ => c*z) hab
    simp only [add_mul,one_mul] at HZ
    have EQ : a*(x+z)+b*(y+z) = a*x+b*y+z := by linarith
    rwa [EQ] at H
  have hL : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ hat S β f y i-hat S β f x i ∧
        hat S β f y i-hat S β f x i ≤ β*(y-x) := by
    intro x hx y hxy
    have hB (j : E) (hj : j ∈ I i) :
        0 ≤ ∫ z, (affineExtend β f (y+z) j-affineExtend β f (x+z) j) ∂S.jumpLaw i j ∧
        (∫ z, (affineExtend β f (y+z) j-affineExtend β f (x+z) j) ∂S.jumpLaw i j) ≤ β*(y-x) := by
      letI : IsProbabilityMeasure (S.jumpLaw i j) :=
        ((hS.1.2.2.1 i).2.2.2.2 j (Finset.mem_filter.mp hj).2.symm).2
      refine ⟨integral_nonneg (fun z => ((hA j).2 _ _ (by linarith)).1),?_⟩
      have H := integral_mono ((Hi i j hj y).sub (Hi i j hj x))
        (integrable_const (β*(y-x)) : Integrable (fun _ : ℝ => β*(y-x)) (S.jumpLaw i j))
        (fun z => by simpa only [Pi.sub_apply,add_sub_add_right_eq_sub] using ((hA j).2 (x+z) (y+z) (by linarith)).2)
      simpa only [Pi.sub_apply,integral_const,probReal_univ,one_smul] using H
    unfold hat
    rw [←Finset.sum_sub_distrib]
    simp only [← mul_sub]
    constructor
    · apply Finset.sum_nonneg
      intro j hj
      change 0 ≤ c i j * _
      rw [←integral_sub (Hi i j hj y) (Hi i j hj x)]
      exact mul_nonneg (hpos i j hj) (hB j hj).1
    · calc
        _ ≤ ∑ j ∈ I i, c i j*(β*(y-x)) := by
          apply Finset.sum_le_sum
          intro j hj
          change c i j * _ ≤ _
          rw [←integral_sub (Hi i j hj y) (Hi i j hj x)]
          exact mul_le_mul_of_nonneg_left (hB j hj).2 (hpos i j hj)
        _ = _ := by rw [←Finset.sum_mul,hcSum,one_mul]
  obtain ⟨_,hS0,hCH,l,hl,hT,hlo⟩ := Mata2024.Bridges.concaveRightSlopes
    (fun x => hat S β f x i) β hC hL
  refine ⟨hC,hL,(hS0 0 le_rfl).2,l,hl.1,?_,hT⟩
  by_contra! h
  let m := (1+l)/2
  have hm₁ : 1 < m := by dsimp [m]; linarith
  have hm₂ : m < l := by dsimp [m]; linarith
  have hBound (j : E) : ∃ C : ℝ, ∀ y, affineExtend β f y j ≤ m*y+C := by
    obtain ⟨l₀,hl₀,hT₀⟩ := (hF j).2.2
    have H : ∀ᶠ x in atTop, rightSlope (fun x => f x j) x < m :=
      hT₀.eventually (Iio_mem_nhds (hl₀.2.trans_lt hm₁))
    obtain ⟨x,hx,hxR⟩ := ((eventually_ge_atTop (0:ℝ)).and H).exists
    obtain ⟨_,_,hChord,_⟩ := Mata2024.Bridges.concaveRightSlopes
      (fun x => f x j) β (hF j).1 (hF j).2.1
    refine ⟨f x j,?_⟩
    intro y
    by_cases hy : y ≤ 0
    · have hβm : m ≤ β := hm₂.le.trans hl.2
      have Hβ := mul_le_mul_of_nonpos_right hβm hy
      have H₀ := ((hF j).2.1 0 le_rfl x hx).1
      simp only [affineExtend,if_pos hy]
      linarith
    · have hy' := (lt_of_not_ge hy).le
      rw [affineExtend,if_neg hy]
      by_cases hxy : x < y
      · have HY := (div_le_iff₀ (sub_pos.mpr hxy)).mp ((hChord x hx y hxy).2.trans hxR.le)
        nlinarith [mul_nonneg (zero_lt_one.trans hm₁).le hx]
      · have H0 := ((hF j).2.1 y hy' x (le_of_not_gt hxy)).1
        exact (sub_nonneg.mp H0).trans (le_add_of_nonneg_left (mul_nonneg (zero_lt_one.trans hm₁).le hy'))
  let C (j : E) := Classical.choose (hBound j)
  let B (j : E) := m*(∫ z,z ∂S.jumpLaw i j)+C j
  have hUpper (x : ℝ) : hat S β f x i ≤ m*x + ∑ j ∈ I i, c i j*B j := by
    change (∑ j ∈ I i, c i j * ∫ z, affineExtend β f (x+z) j ∂S.jumpLaw i j) ≤ _
    have H (j : E) (hj : j ∈ I i) : (∫ z, affineExtend β f (x+z) j ∂S.jumpLaw i j) ≤ m*x+B j := by
      have hij := (Finset.mem_filter.mp hj).2.symm
      letI : IsProbabilityMeasure (S.jumpLaw i j) := ((hS.1.2.2.1 i).2.2.2.2 j hij).2
      have hZ := hS.2.2 i j hij
      have hU := integral_mono (Hi i j hj x) ((((integrable_const x).add hZ).const_mul m).add (integrable_const (C j)))
        (fun z => Classical.choose_spec (hBound j) (x+z))
      change (∫ z, affineExtend β f (x+z) j ∂S.jumpLaw i j) ≤ (∫ z : ℝ, m*(x+z)+C j ∂S.jumpLaw i j) at hU
      rw [integral_add (f := fun z : ℝ => m*(x+z)) (g := fun _ : ℝ => C j) (((integrable_const x).add hZ).const_mul m) (integrable_const _),
        integral_const_mul,integral_add (integrable_const x) hZ] at hU
      simp only [integral_const,probReal_univ,one_smul] at hU
      simpa only [B,mul_add,add_assoc] using hU
    calc
      _ ≤ ∑ j ∈ I i,c i j*(m*x+B j) := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (H j hj) (hpos i j hj))
      _ = _ := by simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hcSum,one_mul]
  let D := (∑ j ∈ I i,c i j*B j) - hat S β f 0 i
  let x := (max D 0 + 1)/(l-m)
  have hx : 0 < x := div_pos (by linarith [le_max_right D 0]) (sub_pos.mpr hm₂)
  have hEq : x*(l-m) = max D 0+1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hm₂.ne')
  have hh : l ≤ (hat S β f x i-hat S β f 0 i)/x := by
    simpa only [sub_zero] using (hlo x hx.le).trans (hCH 0 le_rfl x hx).1
  have H := (le_div_iff₀ hx).mp hh
  have HH := hUpper x
  have HA : x*(l-m) ≤ D := by dsimp only [D]; nlinarith
  linarith [le_max_left D 0]
