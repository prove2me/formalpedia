-- Prove2me | solution 1 for DoubleCorrRME.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-09T23:48:07.807036+00:00
-- url     : https://prove2.me/submissions/a6b9cdb8-4825-4e36-a5c1-616dafd9b30a

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Definitions.hex_83.hex_52.Def_DoubleCorrRME_Model
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Bases
import Mathlib.Analysis.Calculus.MeanValue
import Definitions.hex_e5.hex_fb.Def_DoubleCorrRME_Stability
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b2.hex_a7.Def_DoubleCorrRME_Perm
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Definitions.hex_dd.hex_94.Def_DoubleCorrRME_Params

-- CGFollowupRobustSelfBoundingHerbst
section ReplayedModule0
open Filter Set
open scoped Topology
namespace CondGeoVerif.Supplement

/-- Scalar Herbst step: the entropy differential inequality is integrated
by proving that the log-MGF divided by exp(t)−1 is decreasing. -/
theorem cg_self_bounding_herbst (f f' : ℝ → ℝ) (f0 : f 0 = 0)
    (df : ∀ t, HasDerivAt f (f' t) t)
    (H : ∀ t, 0 < t → (1-Real.exp (-t))*f' t ≤ f t)
    (t : ℝ) (tp : 0 ≤ t) : f t ≤ f' 0*(Real.exp t-1) := by
  rcases tp.eq_or_lt with h | h
  · subst t; simp [f0]
  let g x := f x / (Real.exp x-1)
  have D x (xp : 0 < x) : 0 < Real.exp x-1 := sub_pos.mpr
    (by simpa using Real.exp_lt_exp.mpr xp)
  have gd x (xp : 0 < x) :
      HasDerivAt g ((f' x*(Real.exp x-1) - f x*Real.exp x)/(Real.exp x-1)^2) x :=
    (df x).div ((Real.hasDerivAt_exp x).sub_const 1) (D x xp).ne'
  have gn x (xp : 0 < x) : deriv g x ≤ 0 := by
    rw [(gd x xp).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have E : Real.exp x * ((1-Real.exp (-x))*f' x) = f' x*(Real.exp x-1) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos _).ne']
    have A := mul_le_mul_of_nonneg_left (H x xp) (Real.exp_pos x).le
    rw [E,mul_comm (Real.exp x)] at A
    exact sub_nonpos.mpr A
  have Ag : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx => (gd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun x hx => (gd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      exact gn
  have Lf : Tendsto (fun u => u⁻¹*f u) (𝓝[>] (0:ℝ)) (𝓝 (f' 0)) := by
    simpa only [zero_add,f0,sub_zero,smul_eq_mul] using (df 0).tendsto_slope_zero_right
  have Le : Tendsto (fun u => u⁻¹*(Real.exp u-1)) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)) := by
    simpa only [zero_add,Real.exp_zero,smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  have Lg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (f' 0)) := by
    have T := Lf.div Le (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with x (xp : 0 < x)
    dsimp [g]
    field_simp [xp.ne',(D x xp).ne']
  have v : g t ≤ f' 0 := ge_of_tendsto Lg (by
    filter_upwards [Ioo_mem_nhdsGT h] with x hx
    exact Ag hx.1 h hx.2.le)
  exact (div_le_iff₀ (D t h)).mp v

end CondGeoVerif.Supplement
end ReplayedModule0

-- CGFollowupRobustEntropyChain
section ReplayedModule1
open MeasureTheory
namespace CondGeoVerif.Supplement

noncomputable def cgMeasureEntropy {X : Type*} [MeasurableSpace X] (P : Measure X)
    (w : X → ℝ) : ℝ :=
  (∫ x,w x*Real.log (w x) ∂P) - (∫ x,w x ∂P)*Real.log (∫ x,w x ∂P)

/-- Chain rule for the entropy functional on two independent coordinates.
The remaining step for tensorization is convexity under integration. -/
theorem cg_product_entropy_chain {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (w : X × Y → ℝ) (I : Integrable w (P.prod Q))
    (J : Integrable (fun p => w p*Real.log (w p)) (P.prod Q))
    (K : Integrable (fun x => (∫ y,w (x,y) ∂Q)*Real.log (∫ y,w (x,y) ∂Q)) P) :
    cgMeasureEntropy (P.prod Q) w =
      (∫ x,cgMeasureEntropy Q (fun y => w (x,y)) ∂P) +
      cgMeasureEntropy P (fun x => ∫ y,w (x,y) ∂Q) := by
  unfold cgMeasureEntropy
  rw [integral_prod w I,integral_prod _ J]
  rw [integral_sub J.integral_prod_left K]
  ring

end CondGeoVerif.Supplement
end ReplayedModule1

-- CGFollowupRobustEntropyReference
section ReplayedModule2
open MeasureTheory
namespace CondGeoVerif.Supplement

theorem cg_entropy_positive_relative_charge (x v : ℝ) (xp : 0 < x) (vp : 0 < v) :
    0 ≤ x*(Real.log x-Real.log v)-x+v := by
  have P := Real.log_le_sub_one_of_pos (div_pos vp xp)
  rw [Real.log_div vp.ne' xp.ne'] at P
  have L := mul_le_mul_of_nonneg_left P xp.le
  have E : x*(v/x-1) = v-x := by field_simp [xp.ne']
  rw [E] at L
  linarith

theorem cg_entropy_reference_upper {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (W : X → ℝ) (v : ℝ) (vp : 0 < v)
    (I : Integrable W P) (J : Integrable (fun x => W x * Real.log (W x)) P)
    (mpos : 0 < ∫ x,W x ∂P) :
    (∫ x,W x*Real.log (W x) ∂P) - (∫ x,W x ∂P)*Real.log (∫ x,W x ∂P) ≤
      ∫ x, (W x*(Real.log (W x)-Real.log v)-W x+v) ∂P := by
  let m := ∫ x,W x ∂P
  have D : ∀ x, W x*(Real.log (W x)-Real.log v)-W x+v =
      ((W x*Real.log (W x)-W x*Real.log v)-W x)+v := by
    intro x; ring
  simp_rw [D]
  have A : Integrable (fun x => W x*Real.log v) P := I.mul_const _
  have B : Integrable (fun x => W x*Real.log (W x)-W x*Real.log v) P := J.sub A
  have Bi : Integrable (fun x => (W x*Real.log (W x)-W x*Real.log v)-W x) P := B.sub I
  rw [integral_add Bi (integrable_const v),integral_sub B I,integral_sub J A,
    integral_mul_const,integral_const]
  simp [Measure.real]
  have H := cg_entropy_positive_relative_charge m v mpos vp
  dsimp [m] at H
  linarith

end CondGeoVerif.Supplement
end ReplayedModule2

-- CGFollowupRobustIntegralLogSum
section ReplayedModule3
open MeasureTheory
namespace CondGeoVerif.Supplement

/-- Integral log-sum inequality. A pointwise tangent comparison avoids
constructing a probability measure with density b. -/
theorem cg_integral_log_sum {X : Type*} [MeasurableSpace X] (P : Measure X)
    (a b : X → ℝ) (ap : ∀ x, 0 < a x) (bp : ∀ x, 0 < b x)
    (AI : Integrable a P) (BI : Integrable b P)
    (L : Integrable (fun x => a x*(Real.log (a x)-Real.log (b x))) P)
    (As : 0 < ∫ x,a x ∂P) (Bs : 0 < ∫ x,b x ∂P) :
    (∫ x,a x ∂P)*(Real.log (∫ x,a x ∂P)-Real.log (∫ x,b x ∂P)) ≤
      ∫ x,a x*(Real.log (a x)-Real.log (b x)) ∂P := by
  let A := ∫ x,a x ∂P
  let B := ∫ x,b x ∂P
  let r := A/B
  have rp : 0 < r := div_pos As Bs
  have N : 0 ≤ ∫ x, a x*(Real.log (a x)-Real.log (r*b x))-a x+r*b x ∂P := by
    exact integral_nonneg (fun x => cg_entropy_positive_relative_charge _ _ (ap x) (mul_pos rp (bp x)))
  have P₁ x : a x*(Real.log (a x)-Real.log (r*b x))-a x+r*b x =
      ((a x*(Real.log (a x)-Real.log (b x)) - a x*Real.log r)-a x)+r*b x := by
    rw [Real.log_mul rp.ne' (bp x).ne']; ring
  simp_rw [P₁] at N
  have H : Integrable (fun x => a x*Real.log r) P := AI.mul_const _
  have J : Integrable (fun x => a x*(Real.log (a x)-Real.log (b x))-a x*Real.log r) P := L.sub H
  have K : Integrable (fun x => (a x*(Real.log (a x)-Real.log (b x))-a x*Real.log r)-a x) P := J.sub AI
  rw [integral_add K (BI.const_mul r),integral_sub J AI,integral_sub L H,
    integral_mul_const,integral_const_mul] at N
  change 0 ≤ _ - A*Real.log r - A + r*B at N
  have E : r*B = A := div_mul_cancel₀ _ Bs.ne'
  rw [E,sub_add_cancel] at N
  have F : Real.log r = Real.log A - Real.log B := Real.log_div As.ne' Bs.ne'
  rw [F] at N
  exact sub_nonneg.mp N

end CondGeoVerif.Supplement
end ReplayedModule3

-- CGFollowupRobustEntropyConvexity
section ReplayedModule4
open MeasureTheory
namespace CondGeoVerif.Supplement

/-- Integrating one coordinate cannot increase the average entropy along
the other. This is the convexity half of product entropy tensorization. -/
theorem cg_product_entropy_convexity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (w : X × Y → ℝ) (wp : ∀ p, 0 < w p)
    (I : Integrable w (P.prod Q))
    (J : Integrable (fun p => w p*Real.log (w p)) (P.prod Q))
    (K : Integrable (fun p => w p*Real.log (∫ y,w (p.1,y) ∂Q)) (P.prod Q))
    (Ix : ∀ y, Integrable (fun x => w (x,y)) P)
    (Iy : ∀ x, Integrable (fun y => w (x,y)) Q)
    (Ixy : ∀ x, 0 < ∫ z,w (x,z) ∂Q)
    (Iyx : ∀ y, 0 < ∫ z,w (z,y) ∂P)
    (Lx : ∀ y, Integrable
      (fun x => w (x,y)*(Real.log (w (x,y))-Real.log (∫ z,w (x,z) ∂Q))) P)
    (Hq : Integrable (fun y => (∫ x,w (x,y) ∂P)*Real.log (∫ x,w (x,y) ∂P)) Q)
    (Hp : Integrable (fun x => (∫ y,w (x,y) ∂Q)*Real.log (∫ y,w (x,y) ∂Q)) P)
    (mpos : 0 < ∫ p,w p ∂(P.prod Q)) :
    cgMeasureEntropy Q (fun y => ∫ x,w (x,y) ∂P) ≤
      ∫ x,cgMeasureEntropy Q (fun y => w (x,y)) ∂P := by
  let m := ∫ p,w p ∂(P.prod Q)
  let a y := ∫ x,w (x,y) ∂P
  let b x := ∫ y,w (x,y) ∂Q
  let Z (p : X × Y) := w p*(Real.log (w p)-Real.log (b p.1))
  have ZI : Integrable Z (P.prod Q) := by
    have E : Z = (fun p => w p*Real.log (w p)) -
        (fun p => w p*Real.log (∫ y,w (p.1,y) ∂Q)) := by
      funext p
      change w p*(Real.log (w p)-Real.log (b p.1)) =
        w p*Real.log (w p)-w p*Real.log (b p.1)
      ring
    rw [E]
    exact J.sub K
  have B : (∫ x,b x ∂P) = m := (integral_prod w I).symm
  have A : (∫ y,a y ∂Q) = m := (integral_prod_symm w I).symm
  have U (y : Y) : a y*(Real.log (a y)-Real.log m) ≤ ∫ x,Z (x,y) ∂P := by
    have H := cg_integral_log_sum P (fun x => w (x,y)) b (fun x => wp (x,y))
      Ixy (Ix y) I.integral_prod_left (Lx y) (Iyx y) (by rwa [B])
    simpa only [B] using H
  have W := integral_mono (Hq.sub (I.integral_prod_right.mul_const (Real.log m)))
    ZI.integral_prod_right (fun y => by
      change a y*Real.log (a y)-a y*Real.log m ≤ _
      rw [← mul_sub]; exact U y)
  change (∫ y,(a y*Real.log (a y)-a y*Real.log m) ∂Q) ≤
    ∫ y,∫ x,Z (x,y) ∂P ∂Q at W
  have L : (∫ y,(a y*Real.log (a y)-a y*Real.log m) ∂Q) =
      cgMeasureEntropy Q a := by
    rw [integral_sub Hq (I.integral_prod_right.mul_const _),integral_mul_const,A]
    simp only [cgMeasureEntropy,A,a]
  have F : ∀ᵐ x ∂P, (∫ y,Z (x,y) ∂Q) = cgMeasureEntropy Q (fun y => w (x,y)) := by
    filter_upwards [J.prod_right_ae] with x H
    simp only [Z,mul_sub,Prod.fst]
    rw [integral_sub H ((Iy x).mul_const _),integral_mul_const]
    rfl
  rw [L,← integral_prod_symm Z ZI,integral_prod Z ZI] at W
  exact W.trans_eq (integral_congr_ae F)

end CondGeoVerif.Supplement
end ReplayedModule4

-- CGFollowupRobustGhostSwap
section ReplayedModule5
open MeasureTheory
namespace CondGeoVerif.Supplement

/-- Swap a fixed chosen set of pairs of observations from two independent
identically distributed samples. Their joint law is exactly unchanged. -/
theorem cg_independent_ghost_swap {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (b : ι → Bool) :
    let Q := Measure.pi fun _ : ι => P
    MeasurePreserving
      (fun p : (ι → X) × (ι → X) =>
        (fun i => if b i then p.1 i else p.2 i, fun i => if b i then p.2 i else p.1 i))
      (Q.prod Q) (Q.prod Q) := by
  let Q : Measure (ι → X) := Measure.pi fun _ => P
  let M : Measure (ι → X × X) := Measure.pi fun _ => P.prod P
  let E := MeasurableEquiv.arrowProdEquivProdArrow X X ι
  have Epres : MeasurePreserving E M (Q.prod Q) :=
    measurePreserving_arrowProdEquivProdArrow X X ι (fun _ => P) (fun _ => P)
  let g (i : ι) (z : X × X) := if b i then z else z.swap
  have hp i : MeasurePreserving (g i) (P.prod P) (P.prod P) := by
    cases C : b i
    · simpa [g,C] using (Measure.measurePreserving_swap (μ:=P) (ν:=P))
    · rw [show g i = id by funext x; simp [g,C]]
      exact MeasurePreserving.id (P.prod P)
  have G : MeasurePreserving (fun z i => g i (z i)) M M :=
    measurePreserving_pi (fun i : ι => P.prod P) (fun i : ι => P.prod P) hp
  have H := Epres.comp (G.comp Epres.symm)
  convert H using 1
  funext p
  apply Prod.ext
  · funext i; cases C : b i <;> simp [E,g,C,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow,Function.comp_def,Prod.swap]
  · funext i; cases C : b i <;> simp [E,g,C,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow,Function.comp_def,Prod.swap]

end CondGeoVerif.Supplement
end ReplayedModule5

-- CGFollowupRobustRademacher
section ReplayedModule6
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

def cgSign (p : Bool) : ℝ := if p then 1 else -1

@[simp] theorem cgSign_not (p : Bool) : cgSign (!p) = -cgSign p := by cases p <;> norm_num [cgSign]
@[simp] theorem cgSign_sq (p : Bool) : cgSign p * cgSign p = 1 := by cases p <;> norm_num [cgSign]

def cgSignFlip {ι : Type*} [DecidableEq ι] (i : ι) : Equiv.Perm (ι → Bool) where
  toFun := fun f => Function.update f i (!f i)
  invFun := fun f => Function.update f i (!f i)
  left_inv := fun f => by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]
  right_inv := fun f => by
    funext j
    by_cases h : j=i
    · subst j; simp
    · simp [Function.update_of_ne h]

theorem cg_sign_sum_products {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ f : ι → Bool, cgSign (f i)*cgSign (f j)) =
      if i=j then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  by_cases h : i=j
  · subst j; simp
  rw [if_neg h]
  have F := Equiv.sum_comp (cgSignFlip i)
    (fun f : ι → Bool => cgSign (f i)*cgSign (f j))
  simp only [cgSignFlip,Equiv.coe_fn_mk,Function.update_self,Function.update_of_ne (Ne.symm h),
    cgSign_not,neg_mul,Finset.sum_neg_distrib] at F
  linarith

theorem cg_rademacher_second_moment {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) :
    (∑ f : ι → Bool, ‖∑ i, cgSign (f i) • x i‖^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ i, ‖x i‖^2 := by
  classical
  calc
    _ = ∑ f : ι → Bool, ∑ i : ι, ∑ j : ι,
        (cgSign (f i)*cgSign (f j))*inner ℝ (x i) (x j) := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← real_inner_self_eq_norm_sq,sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_smul_left,real_inner_smul_right]
      ring
    _ = ∑ i : ι, ∑ j : ι, ∑ f : ι → Bool,
        (cgSign (f i)*cgSign (f j))*inner ℝ (x i) (x j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i : ι, (Fintype.card (ι → Bool) : ℝ)*‖x i‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [← Finset.sum_mul,cg_sign_sum_products,ite_mul,zero_mul]
      simp [real_inner_self_eq_norm_sq,Finset.sum_ite_eq,eq_comm (a:=i)]
    _ = _ := (Finset.mul_sum ..).symm

theorem cg_rademacher_first_moment {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) :
    (Fintype.card (ι → Bool) : ℝ)⁻¹ * (∑ f : ι → Bool, ‖∑ i,cgSign (f i) • x i‖) ≤
      Real.sqrt (∑ i, ‖x i‖^2) := by
  classical
  let k := (Fintype.card (ι → Bool) : ℝ)
  let s := ∑ i, ‖x i‖^2
  have K : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  have H := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (ι → Bool))
    (fun f => ‖∑ i,cgSign (f i) • x i‖) (fun _ => 1)
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  rw [cg_rademacher_second_moment x] at H
  change _ ≤ Real.sqrt (k*s) * Real.sqrt k at H
  rw [Real.sqrt_mul K.le] at H
  have E : Real.sqrt k * Real.sqrt s * Real.sqrt k = k * Real.sqrt s := by
    calc
      _ = (Real.sqrt k)^2 * Real.sqrt s := by ring
      _ = _ := by rw [Real.sq_sqrt K.le]
  rw [E] at H
  change k⁻¹ * _ ≤ Real.sqrt s
  rw [inv_mul_eq_div,div_le_iff₀ K,mul_comm]
  exact H

end CondGeoVerif.Supplement
end ReplayedModule6

-- CGFollowupRobustGhostSup
section ReplayedModule7
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_integrable_finset_sup {τ X : Type*} [MeasurableSpace X] (P : Measure X)
    (T : Finset τ) (hne : T.Nonempty) (a : τ → X → ℝ)
    (ha : ∀ t ∈ T, Integrable (a t) P) :
    Integrable (fun x => T.sup' hne (fun t => a t x)) P := by
  classical
  by_cases e : ∃ t, T = {t}
  · obtain ⟨t,rfl⟩ := e
    simpa using ha t (Finset.mem_singleton_self t)
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | insert i s hi IH =>
    have Hs : s.Nonempty := by
      by_contra Z
      have E : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp Z
      exact e ⟨i, by simp [E]⟩
    have I : Integrable (a i) P := ha i (Finset.mem_insert_self _ _)
    have Fa : ∀ j ∈ s, Integrable (a j) P := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    by_cases E : ∃ t, s = {t}
    · obtain ⟨j,rfl⟩ := E
      simp only [Finset.sup'_insert Hs, Finset.sup'_singleton]
      change Integrable (a i ⊔ a j) P
      exact I.sup (Fa j (Finset.mem_singleton_self j))
    · have J := IH Hs Fa E
      simp only [Finset.sup'_insert Hs]
      change Integrable (a i ⊔ (fun x => s.sup' Hs (fun t => a t x))) P
      exact I.sup J

theorem cg_robust_integral_finset_sup_le {τ X : Type*} [MeasurableSpace X] (P : Measure X)
    (T : Finset τ) (hne : T.Nonempty) (a : τ → X → ℝ)
    (ha : ∀ t ∈ T, Integrable (a t) P) :
    T.sup' hne (fun t => ∫ x,a t x ∂P) ≤ ∫ x,T.sup' hne (fun t => a t x) ∂P := by
  apply Finset.sup'_le
  intro t ht
  exact integral_mono (ha t ht) (cg_integrable_finset_sup P T hne a ha)
    (fun x => Finset.le_sup' (fun t => a t x) ht)

theorem cg_robust_ghost_sup_sign_invariant {ι τ X : Type*} [Fintype ι] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (T : Finset τ) (hne : T.Nonempty)
    (g : ι → τ → X → ℝ) (gm : ∀ i t, Measurable (g i t))
    (f : ι → Bool) :
    let Q := Measure.pi fun _ : ι => P
    (∫ p : (ι → X) × (ι → X), T.sup' hne (fun t => ∑ i,(g i t (p.1 i)-g i t (p.2 i)))
      ∂(Q.prod Q)) =
    ∫ p : (ι → X) × (ι → X),
      T.sup' hne (fun t => ∑ i,cgSign (f i)*(g i t (p.1 i)-g i t (p.2 i))) ∂(Q.prod Q) := by
  intro Q
  let G (p : (ι → X) × (ι → X)) :=
    T.sup' hne (fun t => ∑ i, (g i t (p.1 i)-g i t (p.2 i)))
  have gm' : Measurable G := by
    have e : G = T.sup' hne (fun t (p : (ι → X) × (ι → X)) => ∑ i, (g i t (p.1 i)-g i t (p.2 i))) := by
      funext p; unfold G; rw [Finset.sup'_apply]
    rw [e]
    apply Finset.measurable_sup' hne
    intro t _
    exact Finset.measurable_sum _ fun i _ =>
      ((gm i t).comp ((measurable_pi_apply i).comp measurable_fst)).sub
        ((gm i t).comp ((measurable_pi_apply i).comp measurable_snd))
  let S := fun p : (ι → X) × (ι → X) =>
    (fun i => if f i then p.1 i else p.2 i, fun i => if f i then p.2 i else p.1 i)
  have pres : MeasurePreserving S (Q.prod Q) (Q.prod Q) := cg_independent_ghost_swap P f
  change (∫ p,G p ∂(Q.prod Q)) = _
  calc
    _ = ∫ p,G p ∂((Q.prod Q).map S) := by rw [pres.map_eq]
    _ = ∫ p,G (S p) ∂(Q.prod Q) :=
      integral_map pres.measurable.aemeasurable gm'.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      unfold G
      congr 1
      funext t
      apply Finset.sum_congr rfl
      intro i _
      cases C : f i <;> simp [S,C,cgSign] <;> ring

end CondGeoVerif.Supplement
end ReplayedModule7

-- CGFollowupRobustGhostJensen
section ReplayedModule8
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_integral_comp_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) (F : X → Y) (p : MeasurePreserving F P Q)
    (g : Y → ℝ) (gm : AEStronglyMeasurable g Q) :
    (∫ y,g (F y) ∂P) = ∫ y,g y ∂Q := by
  calc
    _ = ∫ y,g y ∂(P.map F) := by
      apply Eq.symm
      exact integral_map p.measurable.aemeasurable (by rw [p.map_eq]; exact gm)
    _ = _ := by rw [p.map_eq]

/-- First half of symmetrization: a ghost sample turns each centered average
into the integral of a same-sized sample difference before taking the max. -/
theorem cg_robust_ghost_jensen {ι τ X : Type*} [Fintype ι] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (T : Finset τ) (hne : T.Nonempty)
    (g : ι → τ → X → ℝ) (gi : ∀ i t, Integrable (g i t) P) :
    let Q := Measure.pi fun _ : ι => P
    (∫ y : ι → X, T.sup' hne (fun t => ∑ i,(g i t (y i) - (∫ x,g i t x ∂P))) ∂Q) ≤
      ∫ p : (ι → X) × (ι → X), T.sup' hne (fun t => ∑ i,(g i t (p.1 i)-g i t (p.2 i)))
        ∂(Q.prod Q) := by
  intro Q
  let G (t : τ) (p : (ι → X) × (ι → X)) := ∑ i,(g i t (p.1 i)-g i t (p.2 i))
  let C (t : τ) (y : ι → X) := ∑ i,(g i t (y i) - (∫ x,g i t x ∂P))
  have VI i t : Integrable (fun y : ι → X => g i t (y i)) Q :=
    (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable (gi i t)
  have VP i t : (∫ y : ι → X,g i t (y i) ∂Q) = ∫ x,g i t x ∂P :=
    cg_integral_comp_preserving _ _ _ (measurePreserving_eval (fun _ : ι => P) i) _ (gi i t).1
  have IC (t : τ) : Integrable (C t) Q := by
    exact integrable_finsetSum _ (fun i _ => (VI i t).sub (integrable_const _))
  have IG (t : τ) : Integrable (G t) (Q.prod Q) := by
    apply integrable_finsetSum
    intro i _
    exact ((VI i t).comp_fst (ν:=Q)).sub ((VI i t).comp_snd (μ:=Q))
  have IIS : Integrable (fun p => T.sup' hne (fun t => G t p)) (Q.prod Q) :=
    cg_integrable_finset_sup _ T hne G (fun t _ => IG t)
  have IIC : Integrable (fun y => T.sup' hne (fun t => C t y)) Q :=
    cg_integrable_finset_sup _ T hne C (fun t _ => IC t)
  change (∫ y,T.sup' hne (fun t => C t y) ∂Q) ≤ _
  rw [integral_prod _ IIS]
  apply integral_mono IIC IIS.integral_prod_left
  intro y
  have IF (t : τ) : Integrable (fun z : ι → X => G t (y,z)) Q := by
    exact integrable_finsetSum _ (fun i _ => (integrable_const (g i t (y i))).sub (VI i t))
  have E (t : τ) : C t y = ∫ z,G t (y,z) ∂Q := by
    let a (i : ι) (z : ι → X) := g i t (y i) - g i t (z i)
    have ai i : Integrable (a i) Q := (integrable_const (g i t (y i))).sub (VI i t)
    calc
      _ = ∑ i, ∫ z,a i z ∂Q := by
        apply Finset.sum_congr rfl
        intro i _
        change _ = ∫ z,g i t (y i) - g i t (z i) ∂Q
        rw [integral_sub (integrable_const (g i t (y i))) (VI i t),VP i t]
        simp [Measure.real,C]
      _ = _ := (integral_finsetSum _ (fun i _ => ai i)).symm
  simpa only [E] using
    cg_robust_integral_finset_sup_le Q T hne (fun t z => G t (y,z)) (fun t _ => IF t)

end CondGeoVerif.Supplement
end ReplayedModule8

-- CGFollowupRobustEntropyBounded
section ReplayedModule9
open MeasureTheory
namespace CondGeoVerif.Supplement

theorem cg_integrable_real_of_abs_bound {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsFiniteMeasure P] (f : X → ℝ) (M : ℝ) (fm : Measurable f) (fb : ∀ x, |f x| ≤ M) :
    Integrable f P := by
  refine (integrable_const M).mono' fm.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  simpa only [Real.norm_eq_abs] using fb x

theorem cg_integral_real_mem_Icc {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (a b : ℝ) (fm : Measurable f)
    (fb : ∀ x, a ≤ f x ∧ f x ≤ b) :
    a ≤ ∫ x,f x ∂P ∧ (∫ x,f x ∂P) ≤ b := by
  have I := cg_integrable_real_of_abs_bound P f (max |a| |b|) fm (fun x =>
    abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le a).trans (fb x).1),
      (fb x).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩)
  constructor
  · simpa [Measure.real] using integral_mono (integrable_const a) I (fun x => (fb x).1)
  · simpa [Measure.real] using integral_mono I (integrable_const b) (fun x => (fb x).2)

theorem cg_integrable_prod_log_of_bounds {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (lo hi : ℝ) (lp : 0 < lo) (hp0 : 0 < hi)
    (c d : Z → ℝ) (cm : Measurable c) (dm : Measurable d)
    (cf : ∀ z, lo ≤ c z ∧ c z ≤ hi) (df : ∀ z, lo ≤ d z ∧ d z ≤ hi) :
    Integrable (fun z => c z * Real.log (d z)) μ := by
  let L := max |Real.log lo| |Real.log hi|
  have logabs x (B : lo ≤ x ∧ x ≤ hi) : |Real.log x| ≤ L := by
    have H₁ := Real.log_le_log lp B.1
    have H₂ := Real.log_le_log (lp.trans_le B.1) B.2
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans H₁),
      H₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  refine cg_integrable_real_of_abs_bound μ _ (hi*L) (cm.mul dm.log) (fun z => ?_)
  rw [abs_mul,abs_of_pos (lp.trans_le (cf z).1)]
  exact mul_le_mul (cf z).2 (logabs _ (df z)) (abs_nonneg _) hp0.le

theorem cg_entropy_convexity_bounded {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (w : X × Y → ℝ) (lo hi : ℝ) (lp : 0 < lo)
    (wm : Measurable w) (wb : ∀ p, lo ≤ w p ∧ w p ≤ hi) :
    cgMeasureEntropy Q (fun y => ∫ x,w (x,y) ∂P) ≤
      ∫ x,cgMeasureEntropy Q (fun y => w (x,y)) ∂P := by
  let a y := ∫ x,w (x,y) ∂P
  let b x := ∫ y,w (x,y) ∂Q
  let L := max |Real.log lo| |Real.log hi|
  have wp p : 0 < w p := lp.trans_le (wb p).1
  have hp0 : 0 < hi := by
    have Xn := MeasureTheory.nonempty_of_isProbabilityMeasure P
    have Yn := MeasureTheory.nonempty_of_isProbabilityMeasure Q
    exact (wp (Classical.choice Xn,Classical.choice Yn)).trans_le (wb _).2
  have wX y : Measurable (fun x => w (x,y)) := wm.comp (measurable_id.prodMk measurable_const)
  have wY x : Measurable (fun y => w (x,y)) := wm.comp (measurable_const.prodMk measurable_id)
  have wabs p : |w p| ≤ hi := by rw [abs_of_pos (wp p)]; exact (wb p).2
  have aB y : lo ≤ a y ∧ a y ≤ hi :=
    cg_integral_real_mem_Icc P _ lo hi (wX y) (fun x => wb (x,y))
  have bB x : lo ≤ b x ∧ b x ≤ hi :=
    cg_integral_real_mem_Icc Q _ lo hi (wY x) (fun y => wb (x,y))
  have am : Measurable a := wm.stronglyMeasurable.integral_prod_left'.measurable
  have bm : Measurable b := wm.stronglyMeasurable.integral_prod_right'.measurable
  have ap y : 0 < a y := lp.trans_le (aB y).1
  have bp x : 0 < b x := lp.trans_le (bB x).1
  have wI := cg_integrable_real_of_abs_bound (P.prod Q) w hi wm wabs
  apply cg_product_entropy_convexity P Q w wp wI
  · exact cg_integrable_prod_log_of_bounds (P.prod Q) lo hi lp hp0 w w wm wm wb wb
  · exact cg_integrable_prod_log_of_bounds (P.prod Q) lo hi lp hp0 w (fun p => b p.1) wm (bm.comp measurable_fst) wb (fun p => bB p.1)
  · intro y; exact cg_integrable_real_of_abs_bound P _ hi (wX y) (fun x => wabs (x,y))
  · intro x; exact cg_integrable_real_of_abs_bound Q _ hi (wY x) (fun y => wabs (x,y))
  · exact bp
  · exact ap
  · intro y
    have I := (cg_integrable_prod_log_of_bounds P lo hi lp hp0 _ _ (wX y) (wX y) (fun x => wb (x,y)) (fun x => wb (x,y))).sub
      (cg_integrable_prod_log_of_bounds P lo hi lp hp0 _ b (wX y) bm (fun x => wb (x,y)) bB)
    have E : (fun x => w (x,y)*(Real.log (w (x,y))-Real.log (b x))) =
        (fun x => w (x,y)*Real.log (w (x,y))) - (fun x => w (x,y)*Real.log (b x)) := by
      funext x; simp only [Pi.sub_apply,mul_sub]
    rw [E]; exact I
  · exact cg_integrable_prod_log_of_bounds Q lo hi lp hp0 a a am am aB aB
  · exact cg_integrable_prod_log_of_bounds P lo hi lp hp0 b b bm bm bB bB
  · exact lp.trans_le (cg_integral_real_mem_Icc (P.prod Q) w lo hi wm wb).1

end CondGeoVerif.Supplement
end ReplayedModule9

-- CGFollowupRobustEntropyTensorTwo
section ReplayedModule10
open MeasureTheory
namespace CondGeoVerif.Supplement

theorem cg_entropy_tensor_two_bounded {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (w : X × Y → ℝ) (lo hi : ℝ) (lp : 0 < lo) (hp : 0 < hi)
    (wm : Measurable w) (wb : ∀ p, lo ≤ w p ∧ w p ≤ hi) :
    cgMeasureEntropy (P.prod Q) w ≤
      (∫ x,cgMeasureEntropy Q (fun y => w (x,y)) ∂P) +
      (∫ y,cgMeasureEntropy P (fun x => w (x,y)) ∂Q) := by
  let b x := ∫ y,w (x,y) ∂Q
  have I := cg_integrable_real_of_abs_bound (P.prod Q) w hi wm (fun p => by
    rw [abs_of_pos (lp.trans_le (wb p).1)]; exact (wb p).2)
  have J := cg_integrable_prod_log_of_bounds (P.prod Q) lo hi lp hp w w wm wm wb wb
  have bm : Measurable b := wm.stronglyMeasurable.integral_prod_right'.measurable
  have bB x : lo ≤ b x ∧ b x ≤ hi := cg_integral_real_mem_Icc Q _ lo hi
    (wm.comp (measurable_const.prodMk measurable_id)) (fun y => wb (x,y))
  have K := cg_integrable_prod_log_of_bounds P lo hi lp hp b b bm bm bB bB
  have chain := cg_product_entropy_chain P Q w I J K
  rw [chain]
  apply add_le_add (le_refl _)
  have convex := cg_entropy_convexity_bounded Q P (fun p : Y × X => w p.swap) lo hi lp
    (wm.comp measurable_swap) (fun p => wb p.swap)
  exact convex

end CondGeoVerif.Supplement
end ReplayedModule10

-- CGFollowupRobustEntropyParam
section ReplayedModule11
open MeasureTheory
namespace CondGeoVerif.Supplement

theorem cg_entropy_comp_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) (F : X ≃ᵐ Y) (H : MeasurePreserving F P Q)
    (w : Y → ℝ) :
    cgMeasureEntropy P (w ∘ F) = cgMeasureEntropy Q w := by
  unfold cgMeasureEntropy
  simp only [Function.comp_def]
  rw [H.integral_comp' (fun y => w y*Real.log (w y)),H.integral_comp' w]

theorem cg_entropy_parameter_measurable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (w : Z × X → ℝ) (wm : Measurable w) :
    Measurable (fun z => cgMeasureEntropy P (fun x => w (z,x))) := by
  unfold cgMeasureEntropy
  have H := (wm.mul wm.log).stronglyMeasurable.integral_prod_right' (ν:=P) |>.measurable
  have M := wm.stronglyMeasurable.integral_prod_right' (ν:=P) |>.measurable
  exact H.sub (M.mul M.log)

theorem cg_entropy_abs_bound {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (w : X → ℝ) (lo hi : ℝ) (lp : 0 < lo) (hp : 0 < hi)
    (wm : Measurable w) (wb : ∀ x, lo ≤ w x ∧ w x ≤ hi) :
    |cgMeasureEntropy P w| ≤ 2*hi*(max |Real.log lo| |Real.log hi|) := by
  let L := max |Real.log lo| |Real.log hi|
  have logabs x (B : lo ≤ x ∧ x ≤ hi) : |Real.log x| ≤ L := by
    have H₁ := Real.log_le_log lp B.1
    have H₂ := Real.log_le_log (lp.trans_le B.1) B.2
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans H₁),
      H₂.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have mB := cg_integral_real_mem_Icc P w lo hi wm wb
  have pnl x (B : lo ≤ x ∧ x ≤ hi) : |x*Real.log x| ≤ hi*L := by
    rw [abs_mul,abs_of_pos (lp.trans_le B.1)]
    exact mul_le_mul B.2 (logabs x B) (abs_nonneg _) hp.le
  have A : |∫ x,w x * Real.log (w x) ∂P| ≤ hi*L := by
    rw [← Real.norm_eq_abs]
    have H := norm_integral_le_of_norm_le_const (μ:=P) (f:=fun x => w x * Real.log (w x))
      (C:=hi*L) (Filter.Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using pnl _ (wb x)))
    simpa [Measure.real] using H
  have B := pnl _ mB
  unfold cgMeasureEntropy
  exact (abs_sub _ _).trans ((add_le_add A B).trans_eq (by ring))

theorem cg_entropy_parameter_integrable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Z) [IsFiniteMeasure Q]
    (w : Z × X → ℝ) (lo hi : ℝ) (lp : 0 < lo) (hp : 0 < hi)
    (wm : Measurable w) (wb : ∀ x, lo ≤ w x ∧ w x ≤ hi) :
    Integrable (fun z => cgMeasureEntropy P (fun x => w (z,x))) Q := by
  apply cg_integrable_real_of_abs_bound Q _ (2*hi*(max |Real.log lo| |Real.log hi|))
    (cg_entropy_parameter_measurable P w wm)
  intro z
  exact cg_entropy_abs_bound P _ lo hi lp hp (wm.comp (measurable_const.prodMk measurable_id)) (fun x => wb (z,x))

end CondGeoVerif.Supplement
end ReplayedModule11

-- CGFollowupRobustEntropyFinTensor
section ReplayedModule12
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_measurable_update_pair {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (i : ι) :
    Measurable (fun p : (ι → X) × X => Function.update p.1 i p.2) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j=i
  · subst j; simpa only [Function.update_self] using
      (measurable_snd : Measurable (fun p : (ι → X) × X => p.2))
  · simpa only [Function.update_of_ne h,Function.comp_def] using
      ((measurable_pi_apply j).comp measurable_fst :
        Measurable (fun p : (ι → X) × X => p.1 j))

set_option maxHeartbeats 1500000 in
theorem cg_entropy_fin_tensor_bounded {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (lo hi : ℝ) (lp : 0 < lo) (hp : 0 < hi)
    (n : ℕ) (w : (Fin n → X) → ℝ) (wm : Measurable w)
    (wb : ∀ z, lo ≤ w z ∧ w z ≤ hi) :
    let Q := Measure.pi fun _ : Fin n => P
    cgMeasureEntropy Q w ≤ ∑ i : Fin n, ∫ z,
      cgMeasureEntropy P (fun x => w (Function.update z i x)) ∂Q := by
  classical
  induction n with
  | zero =>
    let z : Fin 0 → X := fun i => Fin.elim0 i
    have H : w = fun _ => w z := by funext f; rw [Subsingleton.elim f z]
    rw [H]
    simp [cgMeasureEntropy,Measure.real]
  | succ n ih =>
    let Q : Measure (Fin n → X) := Measure.pi fun _ => P
    let V : Measure (Fin (n+1) → X) := Measure.pi fun _ => P
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
    have Epres : MeasurePreserving E (P.prod Q) V :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0).symm
    have Eeq (p : X × (Fin n → X)) : E p = Fin.cons p.1 p.2 := by
      simp [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero']
      rfl
    let W := w ∘ E
    have WM : Measurable W := wm.comp E.measurable
    have WB p : lo ≤ W p ∧ W p ≤ hi := wb (E p)
    have h := cg_entropy_tensor_two_bounded P Q W lo hi lp hp WM WB
    rw [cg_entropy_comp_equiv _ _ E Epres w] at h
    change cgMeasureEntropy V w ≤ ∑ i : Fin (n+1), ∫ z,
      cgMeasureEntropy P (fun x => w (Function.update z i x)) ∂V
    rw [Fin.sum_univ_succ]
    apply h.trans
    have U (i : Fin (n+1)) :
        Integrable (fun z : Fin (n+1) → X => cgMeasureEntropy P (fun x => w (Function.update z i x))) V := by
      exact cg_entropy_parameter_integrable P V _ lo hi lp hp
        (wm.comp (cg_measurable_update_pair i)) (fun p => wb (Function.update p.1 i p.2))
    have R₀ : (∫ z : Fin n → X,cgMeasureEntropy P (fun x => W (x,z)) ∂Q) =
        ∫ z : Fin (n+1) → X,cgMeasureEntropy P (fun x => w (Function.update z 0 x)) ∂V := by
      let F (z : Fin (n+1) → X) := cgMeasureEntropy P (fun x => w (Function.update z 0 x))
      have C : Integrable (F ∘ E) (P.prod Q) := Epres.integrable_comp_of_integrable (U 0)
      rw [← Epres.integral_comp' F,integral_prod (fun p => F (E p)) C]
      have IE (p : X × (Fin n → X)) :
          F (E p) = cgMeasureEntropy P (fun x => W (x,p.2)) := by
        unfold F W
        congr 1
        funext x
        rw [Eeq,Fin.update_cons_zero,Function.comp_apply,Eeq]
      simp_rw [IE]
      simp [Measure.real]
    have R₁ (i : Fin n) :
        (∫ x, ∫ z : Fin n → X,cgMeasureEntropy P (fun y => W (x,Function.update z i y)) ∂Q ∂P) =
        ∫ z : Fin (n+1) → X,cgMeasureEntropy P (fun y => w (Function.update z i.succ y)) ∂V := by
      let F (z : Fin (n+1) → X) := cgMeasureEntropy P (fun x => w (Function.update z i.succ x))
      have C : Integrable (F ∘ E) (P.prod Q) := Epres.integrable_comp_of_integrable (U i.succ)
      rw [← Epres.integral_comp' F,integral_prod (fun p => F (E p)) C]
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with z
      unfold F W
      congr 1
      funext y
      simp only [Function.comp_apply,Eeq,Fin.cons_update]
    have R₁a (i : Fin n) : Integrable
        (fun x => ∫ z : Fin n → X,cgMeasureEntropy P (fun y => W (x,Function.update z i y)) ∂Q) P := by
      let F (z : Fin (n+1) → X) := cgMeasureEntropy P (fun x => w (Function.update z i.succ x))
      have C : Integrable (F ∘ E) (P.prod Q) := Epres.integrable_comp_of_integrable (U i.succ)
      have DE : (fun p : X × (Fin n → X) =>
        cgMeasureEntropy P (fun y => W (p.1,Function.update p.2 i y))) = F ∘ E := by
        funext p
        unfold F W
        congr 1
        funext y
        simp only [Function.comp_apply,Eeq,Fin.cons_update]
      have C' : Integrable (fun p : X × (Fin n → X) =>
        cgMeasureEntropy P (fun y => W (p.1,Function.update p.2 i y))) (P.prod Q) := by rw [DE]; exact C
      exact C'.integral_prod_left
    have Lint : Integrable (fun x => cgMeasureEntropy Q (fun z => W (x,z))) P :=
      cg_entropy_parameter_integrable Q P W lo hi lp hp WM WB
    have Hb x := ih (fun z => W (x,z)) (WM.comp (measurable_const.prodMk measurable_id)) (fun z => WB (x,z))
    have H := integral_mono Lint (integrable_finsetSum _ (fun i _ => R₁a i)) Hb
    rw [integral_finsetSum _ (fun i _ => R₁a i)] at H
    simp_rw [R₁] at H
    simpa only [add_comm] using add_le_add H R₀.le

end CondGeoVerif.Supplement
end ReplayedModule12

-- CGFollowupRobustResampleLaw
section ReplayedModule13
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_independent_resample_preserving {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (i : ι) :
    let Q := Measure.pi fun _ : ι => P
    MeasurePreserving (fun p : (ι → X) × X => Function.update p.1 i p.2)
      (Q.prod P) Q := by
  intro Q
  let U := fun p : (ι → X) × X => Function.update p.1 i p.2
  have UM : Measurable U := cg_measurable_update_pair i
  refine ⟨UM,?_⟩
  symm
  apply Measure.pi_eq
  intro s sm
  have pM : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.pi Set.countable_univ (fun j _ => sm j)
  rw [Measure.map_apply UM pM]
  have E : U ⁻¹' (Set.univ.pi s) = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h
      refine ⟨?_ , ?_⟩
      · intro j
        by_cases e : j=i
        · subst j; simp
        · simpa only [Function.update_of_ne e,U] using h j
      · simpa [U] using h i
    · rintro ⟨h,hi⟩ j
      by_cases e : j=i
      · subst j; simpa [U] using hi
      · simpa only [Function.update_of_ne e,U] using h j
  rw [E,Measure.prod_prod]
  change ((Measure.pi fun _ : ι => P) _) * P (s i) = _
  rw [Measure.pi_pi]
  have J : (∏ j, P ((Function.update s i Set.univ) j)) =
      ∏ j ∈ (Finset.univ : Finset ι).erase i, P (s j) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self,measure_univ,mul_one]
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [J,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem cg_integral_resample {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (i : ι) (F : (ι → X) → ℝ)
    (FI : Integrable F (Measure.pi fun _ : ι => P)) :
    let Q := Measure.pi fun _ : ι => P
    (∫ z,∫ x,F (Function.update z i x) ∂P ∂Q) = ∫ z,F z ∂Q := by
  intro Q
  let U := fun p : (ι → X) × X => Function.update p.1 i p.2
  have H := cg_independent_resample_preserving P i
  have A : Integrable (fun p : (ι → X) × X => F (U p)) (Q.prod P) :=
    H.integrable_comp_of_integrable FI
  rw [← integral_prod (fun p => F (U p)) A]
  exact cg_integral_comp_preserving _ _ U H F FI.1

end CondGeoVerif.Supplement
end ReplayedModule13

-- CGFollowupRobustSelfBoundingEntropy
section ReplayedModule14
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Scalar entropy term for deletion of a partial unit. -/
theorem cg_self_bounding_exp_charge (s d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    Real.exp (-(s*d))+s*d-1 ≤ d*(Real.exp (-s)+s-1) := by
  have H := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-s))
    (sub_nonneg.mpr d1) d0 (by ring : 1-d+d=1)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at H
  rw [show -(s*d)=d*(-s) by ring]
  nlinarith

theorem cg_self_bounding_sum_exp_charge {ι : Type*} [Fintype ι]
    (D : ι → ℝ) (s Z : ℝ) (D0 : ∀ i, 0 ≤ D i) (D1 : ∀ i, D i ≤ 1)
    (sumD : ∑ i,D i ≤ Z) :
    ∑ i,(Real.exp (-(s*D i))+s*D i-1) ≤ (Real.exp (-s)+s-1)*Z := by
  have H0 : 0 ≤ Real.exp (-s)+s-1 := by linarith [Real.add_one_le_exp (-s)]
  calc
    _ ≤ ∑ i,D i*(Real.exp (-s)+s-1) :=
      Finset.sum_le_sum (fun i _ => cg_self_bounding_exp_charge s (D i) (D0 i) (D1 i))
    _ = (Real.exp (-s)+s-1)*∑ i,D i := by rw [← Finset.sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left sumD H0

end CondGeoVerif.Supplement
end ReplayedModule14

-- CGFollowupRobustSelfBoundingTensor
section ReplayedModule15
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Entropy bound for the exponential of a nonnegative self-bounding
function of independent coordinates, with each deletion charged at most one. -/
theorem cg_self_bounding_entropy_tensor {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    (Z : (Fin n → X) → ℝ) (Zdel : Fin n → (Fin n → X) → ℝ)
    (M : ℝ) (M0 : 0 ≤ M) (Zm : Measurable Z) (Zdm : ∀ i, Measurable (Zdel i))
    (bounds : ∀ z, 0 ≤ Z z ∧ Z z ≤ M)
    (inv : ∀ i z x, Zdel i (Function.update z i x) = Zdel i z)
    (diff : ∀ i z, 0 ≤ Z z-Zdel i z ∧ Z z-Zdel i z ≤ 1)
    (sumD : ∀ z, (∑ i, (Z z-Zdel i z)) ≤ Z z) (s : ℝ) (s0 : 0 ≤ s) :
    let Q := Measure.pi fun _ : Fin n => P
    cgMeasureEntropy Q (fun z => Real.exp (s*Z z)) ≤
      (Real.exp (-s)+s-1)*(∫ z,Real.exp (s*Z z)*Z z ∂Q) := by
  intro Q
  let W z := Real.exp (s*Z z)
  let B := Real.exp (s*M)
  have Bp : 0 < B := Real.exp_pos _
  have Wm : Measurable W := (measurable_const.mul Zm).exp
  have Wb z : 1 ≤ W z ∧ W z ≤ B := by
    refine ⟨Real.one_le_exp (mul_nonneg s0 (bounds z).1),?_⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (bounds z).2 s0)
  let δ (i : Fin n) (z : Fin n → X) := Z z-Zdel i z
  let f (i : Fin n) (z : Fin n → X) :=
    W z*(Real.exp (-(s*δ i z))+s*δ i z-1)
  have fm i : Measurable (f i) := by
    have dM : Measurable (δ i) := Zm.sub (Zdm i)
    have SM := (measurable_const (a:=s)).mul dM
    exact Wm.mul ((SM.neg.exp.add SM).sub_const 1)
  have fI i : Integrable (f i) Q := by
    refine cg_integrable_real_of_abs_bound Q _ (B*s) (fm i) (fun z => ?_)
    have d0 := (diff i z).1
    have d1 := (diff i z).2
    have p0 : 0 ≤ s*δ i z := mul_nonneg s0 d0
    have p1 : s*δ i z ≤ s := mul_le_of_le_one_right s0 d1
    have e0 : 0 ≤ Real.exp (-(s*δ i z))+s*δ i z-1 := by
      linarith [Real.add_one_le_exp (-(s*δ i z))]
    have e1 : Real.exp (-(s*δ i z))+s*δ i z-1 ≤ s := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr p0)]
    rw [show f i z = W z*(Real.exp (-(s*δ i z))+s*δ i z-1) by rfl,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le e0)]
    exact mul_le_mul (Wb z).2 e1 e0 Bp.le
  have S i z : cgMeasureEntropy P (fun x => W (Function.update z i x)) ≤
      ∫ x,f i (Function.update z i x) ∂P := by
    let V := fun x => W (Function.update z i x)
    have Vm : Measurable V := Wm.comp
      ((cg_measurable_update_pair i).comp (measurable_const.prodMk measurable_id))
    have Gr x : 1 ≤ V x ∧ V x ≤ B := Wb _
    have VI : Integrable V P := cg_integrable_real_of_abs_bound _ _ B Vm (fun x => by
      rw [abs_of_nonneg (zero_le_one.trans (Gr x).1)]; exact (Gr x).2)
    have VJ := cg_integrable_prod_log_of_bounds P 1 B (by norm_num) Bp V V Vm Vm Gr Gr
    have Vpos : 0 < ∫ x,V x ∂P :=
      (by norm_num : (0:ℝ) < 1).trans_le (cg_integral_real_mem_Icc P V 1 B Vm Gr).1
    let v := Real.exp (s*Zdel i z)
    have H := cg_entropy_reference_upper P V v (Real.exp_pos _) VI VJ Vpos
    change cgMeasureEntropy P V ≤ _
    unfold cgMeasureEntropy
    apply H.trans_eq
    symm
    apply integral_congr_ae
    filter_upwards with x
    let y := Function.update z i x
    change f i y = W y*(Real.log (W y)-Real.log v)-W y+v
    have eqd : s*Zdel i z = s*Z y - s*δ i y := by
      dsimp [δ,y]; rw [inv]; ring
    have Eq : v = W y * Real.exp (-(s*δ i y)) := by
      dsimp [v,W]
      rw [eqd,sub_eq_add_neg,Real.exp_add]
    have Log : Real.log (W y)-Real.log v=s*δ i y := by
      dsimp [W,v]; simp only [Real.log_exp]; linarith
    rw [Log,Eq]
    dsimp [f]
    ring
  have R i : Integrable
      (fun z : Fin n → X => cgMeasureEntropy P (fun x => W (Function.update z i x))) Q :=
    cg_entropy_parameter_integrable P Q _ 1 B (by norm_num) Bp
      (Wm.comp (cg_measurable_update_pair i)) (fun p => Wb _)
  have C i : Integrable (fun z : Fin n → X => ∫ x,f i (Function.update z i x) ∂P) Q :=
    ((cg_independent_resample_preserving P i).integrable_comp_of_integrable (fI i)).integral_prod_left
  have S' i : (∫ z,cgMeasureEntropy P (fun x => W (Function.update z i x)) ∂Q) ≤ ∫ z,f i z ∂Q :=
    (integral_mono (R i) (C i) (S i)).trans_eq (cg_integral_resample P i (f i) (fI i))
  have WI : Integrable (fun z => W z*Z z) Q := by
    refine cg_integrable_real_of_abs_bound Q _ (B*M) (Wm.mul Zm) (fun z => ?_)
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (bounds z).1)]
    exact mul_le_mul (Wb z).2 (bounds z).2 (bounds z).1 Bp.le
  calc
    _ ≤ ∑ i,∫ z,cgMeasureEntropy P (fun x => W (Function.update z i x)) ∂Q :=
      cg_entropy_fin_tensor_bounded P 1 B (by norm_num) Bp n W Wm Wb
    _ ≤ ∑ i,∫ z,f i z ∂Q := Finset.sum_le_sum (fun i _ => S' i)
    _ = ∫ z,∑ i,f i z ∂Q := (integral_finsetSum _ (fun i _ => fI i)).symm
    _ ≤ ∫ z,(Real.exp (-s)+s-1)*(W z*Z z) ∂Q := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => fI i)) (WI.const_mul _)
      intro z
      simp only [f,← Finset.mul_sum]
      rw [mul_comm (Real.exp (-s)+s-1),mul_assoc]
      have HH := cg_self_bounding_sum_exp_charge (fun i => δ i z) s (Z z)
        (fun i => (diff i z).1) (fun i => (diff i z).2) (sumD z)
      rw [mul_comm (Z z) (Real.exp (-s)+s-1)]
      exact mul_le_mul_of_nonneg_left HH (Real.exp_pos _).le
    _ = _ := integral_const_mul ..

end CondGeoVerif.Supplement
end ReplayedModule15

-- CGFollowupRobustSelfBoundingMGF
section ReplayedModule16
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Poisson-type MGF bound proved from finite-product entropy, for arbitrary
probability laws on each coordinate and a bounded self-bounding function. -/
theorem cg_self_bounding_mgf {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    (Z : (Fin n → X) → ℝ) (Zdel : Fin n → (Fin n → X) → ℝ)
    (M : ℝ) (M0 : 0 ≤ M) (Zm : Measurable Z) (Zdm : ∀ i, Measurable (Zdel i))
    (bounds : ∀ z, 0 ≤ Z z ∧ Z z ≤ M)
    (inv : ∀ i z x, Zdel i (Function.update z i x) = Zdel i z)
    (diff : ∀ i z, 0 ≤ Z z-Zdel i z ∧ Z z-Zdel i z ≤ 1)
    (sumD : ∀ z, (∑ i, (Z z-Zdel i z)) ≤ Z z) (s : ℝ) (s0 : 0 ≤ s) :
    let Q := Measure.pi fun _ : Fin n => P
    (∫ z,Real.exp (s*Z z) ∂Q) ≤ Real.exp ((∫ z,Z z ∂Q)*(Real.exp s-1)) := by
  intro Q
  let m := mgf Z Q
  let dm t := ∫ z, Z z*Real.exp (t*Z z) ∂Q
  let f t := Real.log (m t)
  let df t := dm t/(m t)
  have exInt t : Integrable (fun z => Real.exp (t*Z z)) Q := by
    refine cg_integrable_real_of_abs_bound Q _ (Real.exp (|t| * M))
      ((measurable_const (a:=t)).mul Zm).exp (fun z => ?_)
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) (bounds z).1).trans
      (mul_le_mul_of_nonneg_left (bounds z).2 (abs_nonneg _))
  have expSet : integrableExpSet Z Q = Set.univ := by ext t; simp [integrableExpSet,exInt]
  have mp t : 0 < m t := mgf_pos (exInt t)
  have Dm t : HasDerivAt m (dm t) t := hasDerivAt_mgf (by rw [expSet,interior_univ]; trivial)
  have Df t : HasDerivAt f (df t) t := (Dm t).log (mp t).ne'
  have F0 : f 0 = 0 := by simp [f,m,mgf_zero]
  have d0 : df 0 = ∫ z,Z z ∂Q := by simp [df,dm,m,mgf_zero]
  have diffl t (tp : 0 < t) : (1-Real.exp (-t))*df t ≤ f t := by
    have H := cg_self_bounding_entropy_tensor P n Z Zdel M M0 Zm Zdm bounds inv diff sumD t tp.le
    have WW : (∫ z, Real.exp (t*Z z)*Z z ∂Q) = dm t := by
      simp only [dm,mul_comm (Z _)]
    have I : (∫ z,Real.exp (t*Z z)*Real.log (Real.exp (t*Z z)) ∂Q) = t*dm t := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [Real.log_exp]
      ring
    change cgMeasureEntropy Q (fun z => Real.exp (t*Z z)) ≤ _ at H
    unfold cgMeasureEntropy at H
    rw [WW,I] at H
    change t*dm t - m t*f t ≤ (Real.exp (-t)+t-1)*dm t at H
    have E : (1-Real.exp (-t))*dm t ≤ f t*m t := by nlinarith
    dsimp [df]
    rw [← mul_div_assoc,div_le_iff₀ (mp t)]
    exact E
  have H := cg_self_bounding_herbst f df F0 Df diffl s s0
  rw [d0] at H
  have A := Real.exp_le_exp.mpr H
  change Real.exp (Real.log (m s)) ≤ _ at A
  rwa [Real.exp_log (mp s)] at A

end CondGeoVerif.Supplement
end ReplayedModule16

-- CGFollowupRobustSelfBoundingTail
section ReplayedModule17
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal
namespace CondGeoVerif.Supplement

/-- A one-parameter Chernoff consequence of the self-bounding MGF. -/
theorem cg_self_bounding_tail_one {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (n : ℕ)
    (Z : (Fin n → X) → ℝ) (Zdel : Fin n → (Fin n → X) → ℝ)
    (M : ℝ) (M0 : 0 ≤ M) (Zm : Measurable Z) (Zdm : ∀ i, Measurable (Zdel i))
    (bounds : ∀ z, 0 ≤ Z z ∧ Z z ≤ M)
    (inv : ∀ i z x, Zdel i (Function.update z i x) = Zdel i z)
    (diff : ∀ i z, 0 ≤ Z z-Zdel i z ∧ Z z-Zdel i z ≤ 1)
    (sumD : ∀ z, (∑ i, (Z z-Zdel i z)) ≤ Z z) (q : ℝ) (qp : 0 < q) :
    let Q := Measure.pi fun _ : Fin n => P
    Q {z | (Real.exp 1-1)*(∫ v,Z v ∂Q)+Real.log (1/q) ≤ Z z} ≤ ENNReal.ofReal q := by
  intro Q
  let a := (Real.exp 1-1)*(∫ v,Z v ∂Q)+Real.log (1/q)
  have I : Integrable (fun z => Real.exp (1*Z z)) Q := by
    refine cg_integrable_real_of_abs_bound _ _ (Real.exp M)
      ((measurable_const (a:=(1:ℝ))).mul Zm).exp (fun z => ?_)
    rw [abs_of_pos (Real.exp_pos _),one_mul,Real.exp_le_exp]
    exact (bounds z).2
  have H := cg_self_bounding_mgf P n Z Zdel M M0 Zm Zdm bounds inv diff sumD 1 (by norm_num)
  have A := measure_ge_le_exp_mul_mgf (X:=Z) (μ:=Q) a (show (0:ℝ) ≤ 1 by norm_num) I
  have E : Real.exp (-(1:ℝ)*a)*Real.exp ((∫ v,Z v ∂Q)*(Real.exp 1-1)) = q := by
    rw [← Real.exp_add]
    have K : -(1:ℝ)*a + (∫ v,Z v ∂Q)*(Real.exp 1-1) = -Real.log (1/q) := by
      dsimp [a]; ring
    rw [K,Real.exp_neg,Real.exp_log (one_div_pos.mpr qp),one_div,inv_inv]
  change Q {z | a ≤ Z z} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ _ := A
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq E

end CondGeoVerif.Supplement
end ReplayedModule17

-- CGFollowupRobustContractionPair
section ReplayedModule18
open Finset
namespace CondGeoVerif.Supplement

/-- Two-sign comparison behind contraction of finite Rademacher averages. -/
theorem cg_contraction_two_signs {ι : Type*} (T : Finset ι) (hne : T.Nonempty)
    (b x : ι → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (Lip : ∀ a c, |φ a-φ c| ≤ L*|a-c|) :
    T.sup' hne (fun i => b i+φ (x i)) + T.sup' hne (fun i => b i-φ (x i)) ≤
      T.sup' hne (fun i => b i+L*x i) + T.sup' hne (fun i => b i-L*x i) := by
  obtain ⟨i,hi,Mi⟩ := Finset.exists_mem_eq_sup' hne (fun i => b i+φ (x i))
  obtain ⟨j,hj,Mj⟩ := Finset.exists_mem_eq_sup' hne (fun i => b i-φ (x i))
  rw [Mi,Mj]
  have F := (le_abs_self (φ (x i)-φ (x j))).trans (Lip (x i) (x j))
  by_cases z : x j ≤ x i
  · rw [abs_of_nonneg (sub_nonneg.mpr z)] at F
    have I : b i+L*x i ≤ T.sup' hne (fun k => b k+L*x k) := Finset.le_sup' (fun k => b k+L*x k) hi
    have J : b j-L*x j ≤ T.sup' hne (fun k => b k-L*x k) := Finset.le_sup' (fun k => b k-L*x k) hj
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge z))] at F
    have I : b j+L*x j ≤ T.sup' hne (fun k => b k+L*x k) := Finset.le_sup' (fun k => b k+L*x k) hj
    have J : b i-L*x i ≤ T.sup' hne (fun k => b k-L*x k) := Finset.le_sup' (fun k => b k-L*x k) hi
    nlinarith

end CondGeoVerif.Supplement
end ReplayedModule18

-- CGFollowupRobustContraction
section ReplayedModule19
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_sign_sum_condition {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (F : (ι → Bool) → ℝ) :
    (∑ f : ι → Bool, (F (Function.update f i true) + F (Function.update f i false))) =
      2*∑ f : ι → Bool,F f := by
  have E f : F (Function.update f i true) + F (Function.update f i false) =
      F f + F (cgSignFlip i f) := by
    have H := Function.update_eq_self i f
    cases C : f i with
    | false =>
        rw [C] at H
        simp [cgSignFlip,C,H,add_comm]
    | true =>
        rw [C] at H
        simp [cgSignFlip,C,H]
  simp_rw [E,Finset.sum_add_distrib,Equiv.sum_comp (cgSignFlip i) F]
  ring

noncomputable def cgSignMax {ι τ : Type*} [Fintype ι]
    (T : Finset τ) (hne : T.Nonempty) (x : ι → τ → ℝ)
    (f : ι → Bool) : ℝ := T.sup' hne (fun t => ∑ i,cgSign (f i)*x i t)

theorem cg_signMax_replace {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset τ) (hne : T.Nonempty)
    (w : ι → τ → ℝ) (i : ι) (x : τ → ℝ) (f : ι → Bool) (z : Bool) :
    cgSignMax T hne (Function.update w i x) (Function.update f i z) =
      T.sup' hne (fun t => (∑ j ∈ (Finset.univ : Finset ι).erase i,cgSign (f j)*w j t) +
        cgSign z*x t) := by
  unfold cgSignMax
  congr 1
  funext t
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  rw [Function.update_of_ne h,Function.update_of_ne h]

theorem cg_sign_contraction_one {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset τ) (hne : T.Nonempty)
    (w : ι → τ → ℝ) (i : ι) (x : τ → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (Lip : ∀ a c, |φ a-φ c| ≤ L*|a-c|) :
    (∑ f : ι → Bool, cgSignMax T hne (Function.update w i (fun t => φ (x t))) f) ≤
      ∑ f : ι → Bool, cgSignMax T hne (Function.update w i (fun t => L*x t)) f := by
  let F := cgSignMax T hne (Function.update w i (fun t => φ (x t)))
  let G := cgSignMax T hne (Function.update w i (fun t => L*x t))
  have C f : F (Function.update f i true)+F (Function.update f i false) ≤
      G (Function.update f i true)+G (Function.update f i false) := by
    have t : cgSign true = 1 := rfl
    have j : cgSign false = -1 := rfl
    simpa only [F,G,cg_signMax_replace,t,j,one_mul,neg_one_mul,sub_eq_add_neg] using
      cg_contraction_two_signs T hne
        (fun t => ∑ j ∈ (Finset.univ : Finset ι).erase i,cgSign (f j)*w j t)
        x φ L Lip
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (ι → Bool))) (fun f _ => C f)
  rw [cg_sign_sum_condition i F,cg_sign_sum_condition i G] at H
  exact le_of_mul_le_mul_left H (by norm_num)

set_option maxHeartbeats 1500000 in
/-- Finite one-sided Rademacher contraction: componentwise scalar contraction
can only decrease the expected best signed sum over the finite class. -/
theorem cg_sign_contraction {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset τ) (hne : T.Nonempty)
    (x : ι → τ → ℝ) (φ : ι → ℝ → ℝ) (L : ℝ)
    (Lip : ∀ i a c, |φ i a-φ i c| ≤ L*|a-c|) :
    (∑ f : ι → Bool, cgSignMax T hne (fun i t => φ i (x i t)) f) ≤
      ∑ f : ι → Bool, cgSignMax T hne (fun i t => L*x i t) f := by
  let A (S : Finset ι) (i : ι) (t : τ) := if i ∈ S then φ i (x i t) else L*x i t
  have B (S : Finset ι) :
      (∑ f : ι → Bool, cgSignMax T hne (A S) f) ≤
        ∑ f : ι → Bool, cgSignMax T hne (fun i t => L*x i t) f := by
    induction S using Finset.induction_on with
    | empty => simp [A]
    | insert i S hi IH =>
      have F : A (insert i S) = Function.update (A S) i (fun t => φ i (x i t)) := by
        funext j t
        by_cases H : j=i
        · subst j; simp [A]
        · simp [A,H,Function.update_of_ne H]
      have G : Function.update (A S) i (fun t => L*x i t) = A S := by
        have E : (fun t => L*x i t) = A S i := by funext t; simp [A,hi]
        rw [E,Function.update_eq_self]
      rw [F]
      exact (cg_sign_contraction_one T hne (A S) i (x i) (φ i) L (Lip i)).trans
        (by rwa [G])
  simpa only [A,Finset.mem_univ,if_true] using B Finset.univ

end CondGeoVerif.Supplement
end ReplayedModule19

-- CGFollowupRobustTrace
section ReplayedModule20
open MeasureTheory Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_cov_trace_le {d : ℕ} (P : Measure (Vec d)) [IsProbabilityMeasure P]
    (H : IsBoundedCovLaw P) :
    (∫ x, ‖x - popMean P‖^2 ∂P) ≤ (d : ℝ) := by
  classical
  let μ := popMean P
  have Hc : MemLp (fun x : Vec d => x - μ) 2 P := H.1.sub (memLp_const μ)
  have f : Integrable (fun x : Vec d => ‖x - μ‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm Hc.aestronglyMeasurable).mp Hc
  have comp (i : Fin d) : Integrable (fun x : Vec d => ((x - μ) i)^2) P := by
    apply Integrable.mono' f
    · exact (by fun_prop : Continuous (fun x : Vec d => ((x - μ) i)^2)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ((x - μ) j)) (mem_univ i)
  have each (i : Fin d) : (∫ x, ((x-μ) i)^2 ∂P) ≤ 1 := by
    let u : Vec d := EuclideanSpace.single i 1
    have e (x : Vec d) : inner ℝ u (x-μ) = (x-μ) i := by
      simp [u,EuclideanSpace.inner_single_left]
    have un : ‖u‖ = 1 := by simp [u]
    have HX := H.2 u
    change (∫ x, (inner ℝ u (x-μ))^2 ∂P) ≤ (1:ℝ)*‖u‖^2 at HX
    simp_rw [e,un,one_pow,mul_one] at HX
    exact HX
  calc
    _ = ∑ i : Fin d, ∫ x, ((x-μ) i)^2 ∂P := by
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      exact integral_finsetSum _ (fun i _ => comp i)
    _ ≤ ∑ _i : Fin d, (1:ℝ) := sum_le_sum (fun i _ => each i)
    _ = _ := by simp

end CondGeoVerif.Supplement
end ReplayedModule20

-- CGFollowupRobustClippedSquare
section ReplayedModule21
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustClippedSq (R x : ℝ) : ℝ := min (x^2) (R^2)

theorem cg_robust_clipped_sq_as_abs (R x : ℝ) (R0 : 0 ≤ R) :
    cgRobustClippedSq R x = (min |x| R)^2 := by
  by_cases h : |x| ≤ R
  · rw [min_eq_left h,sq_abs]
    exact min_eq_left (by nlinarith [abs_nonneg x,sq_abs x])
  · have hh : R ≤ |x| := (lt_of_not_ge h).le
    rw [min_eq_right hh]
    exact min_eq_right (by nlinarith [abs_nonneg x,sq_abs x])

theorem cg_robust_clipped_sq_lipschitz (R x y : ℝ) (R0 : 0 ≤ R) :
    |cgRobustClippedSq R x-cgRobustClippedSq R y| ≤ (2*R)*|x-y| := by
  rw [cg_robust_clipped_sq_as_abs R x R0,cg_robust_clipped_sq_as_abs R y R0]
  let a := min |x| R
  let b := min |y| R
  have ab : |a-b| ≤ |x-y| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self,abs_zero,max_eq_left (abs_nonneg (|x|-|y|))]
    exact abs_abs_sub_abs_le_abs_sub _ _
  have s0 : 0 ≤ a+b := add_nonneg (le_min (abs_nonneg _) R0) (le_min (abs_nonneg _) R0)
  have s1 : a+b ≤ 2*R := by
    dsimp [a,b]
    linarith [min_le_right |x| R, min_le_right |y| R]
  change |a^2-b^2| ≤ _
  rw [show a^2-b^2=(a-b)*(a+b) by ring,abs_mul,abs_of_nonneg s0,mul_comm (2*R)]
  exact mul_le_mul ab s1 s0 (abs_nonneg _)

theorem cg_robust_clipped_sq_integral_moments {d : ℕ} (P : Measure (Vec d))
    [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P) (u : Vec d) (R : ℝ) :
    let g := fun x => cgRobustClippedSq R (inner ℝ u (x-popMean P))
    Integrable g P ∧ Integrable (fun x => (g x)^2) P ∧
      (∫ x, g x ∂P) ≤ ‖u‖^2 ∧
      (∫ x, (g x)^2 ∂P) ≤ R^2*‖u‖^2 := by
  intro g
  have G : Continuous g := by
    dsimp [g,cgRobustClippedSq]
    fun_prop
  have nonneg x : 0 ≤ g x := le_min (sq_nonneg _) (sq_nonneg _)
  have ceiling x : g x ≤ R^2 := min_le_right _ _
  have I : Integrable g P := (integrable_const (R^2)).mono' G.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (nonneg x)] using ceiling x))
  have J : Integrable (fun x => (g x)^2) P := by
    apply (integrable_const ((R^2)^2)).mono' (G.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (g x)^2 ≤ (R^2)^2
    exact pow_le_pow_left₀ (nonneg x) (ceiling x) 2
  let p := fun x : Vec d => inner ℝ u (x-popMean P)
  have pcont : Continuous p := by dsimp [p]; fun_prop
  have hp := hP.1.sub (memLp_const (popMean P))
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have Ip : Integrable (fun x => (p x)^2) P := by
    apply (hi.const_mul (‖u‖^2)).mono' (pcont.pow 2).aestronglyMeasurable
    filter_upwards with x
    have H := abs_real_inner_le_norm u (x - popMean P)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have L := mul_self_le_mul_self (abs_nonneg _) H
    simpa [p,pow_two,abs_mul_abs_self,mul_assoc,mul_left_comm,mul_comm] using L
  have M : (∫ x,g x ∂P) ≤ ‖u‖^2 :=
    (integral_mono I Ip fun x => min_le_left _ _).trans (by simpa only [one_mul] using hP.2 u)
  have F : (∫ x,(g x)^2 ∂P) ≤ R^2*(∫ x,g x ∂P) := by
    rw [← integral_const_mul]
    exact integral_mono J (I.const_mul _) fun x => by
      nlinarith [mul_nonneg (nonneg x) (sub_nonneg.mpr (ceiling x))]
  exact ⟨I,J,M,F.trans (mul_le_mul_of_nonneg_left M (sq_nonneg _))⟩

end CondGeoVerif.Supplement
end ReplayedModule21

-- CGFollowupRobustClippedComplexity
section ReplayedModule22
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

/-- Finite-class signed complexity of the clipped square projections on any
deterministic data. The bound depends on total norm-square, not class size. -/
theorem cg_robust_clipped_signed_complexity {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d) (x : ι → Vec d)
    (R C : ℝ) (R0 : 0 ≤ R) (C0 : 0 ≤ C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C) :
    (Fintype.card (ι → Bool) : ℝ)⁻¹ *
      (∑ f : ι → Bool, cgSignMax T hne
        (fun i t => cgRobustClippedSq R (inner ℝ (u t) (x i))) f) ≤
      (2*R*C)*Real.sqrt (∑ i, ‖x i‖^2) := by
  let k := (Fintype.card (ι → Bool) : ℝ)
  let L := 2*R
  have K : 0 ≤ k⁻¹ := by dsimp [k]; positivity
  have L0 : 0 ≤ L := by dsimp [L]; positivity
  have H := cg_sign_contraction T hne (fun i t => inner ℝ (u t) (x i))
    (fun _ => cgRobustClippedSq R) L (fun _ a b => cg_robust_clipped_sq_lipschitz R a b R0)
  have supBound (f : ι → Bool) :
      cgSignMax T hne (fun i t => L*inner ℝ (u t) (x i)) f ≤
        (L*C)*‖∑ i, cgSign (f i) • x i‖ := by
    unfold cgSignMax
    apply Finset.sup'_le
    intro t ht
    let y := ∑ i,cgSign (f i) • x i
    have I : ∑ i,cgSign (f i)*(L*inner ℝ (u t) (x i)) =
        L*inner ℝ (u t) y := by
      unfold y
      simp only [inner_sum,real_inner_smul_right,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [I]
    calc
      _ ≤ L*(‖u t‖*‖y‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) L0
      _ ≤ L*(C*‖y‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (dir t ht) (norm_nonneg _)) L0
      _ = _ := by dsimp [y]; ring
  change k⁻¹ * _ ≤ (L*C)*_
  calc
    _ ≤ k⁻¹ * (∑ f, cgSignMax T hne (fun i t => L*inner ℝ (u t) (x i)) f) :=
      mul_le_mul_of_nonneg_left H K
    _ ≤ k⁻¹ * (∑ f : ι → Bool, (L*C)*‖∑ i,cgSign (f i) • x i‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun f _ => supBound f)) K
    _ = (L*C)*(k⁻¹ * ∑ f : ι → Bool, ‖∑ i,cgSign (f i) • x i‖) := by
      rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cg_rademacher_first_moment x) (mul_nonneg L0 C0)

end CondGeoVerif.Supplement
end ReplayedModule22

-- CGFollowupRobustClippedExpected
section ReplayedModule23
open MeasureTheory DoubleCorrRME Finset
open scoped ENNReal BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_integral_sqrt_le_sqrt_integral {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (f : X → ℝ) (I : Integrable f P) (h0 : ∀ x, 0 ≤ f x) :
    (∫ x,Real.sqrt (f x) ∂P) ≤ Real.sqrt (∫ x,f x ∂P) := by
  have K : Integrable (fun x => Real.sqrt (f x)) P := by
    refine (I.add (integrable_const 1)).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable I.1) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply]
    nlinarith [Real.sq_sqrt (h0 x),sq_nonneg (Real.sqrt (f x) - 1)]
  let m := ∫ x, Real.sqrt (f x) ∂P
  have m0 : 0 ≤ m := integral_nonneg (fun _ => Real.sqrt_nonneg _)
  have f0 : 0 ≤ ∫ x, f x ∂P := integral_nonneg h0
  have N : 0 ≤ ∫ x, (Real.sqrt (f x)-m)^2 ∂P := integral_nonneg (fun _ => sq_nonneg _)
  have E : (fun x => (Real.sqrt (f x)-m)^2) =
      (f - (fun x => (2*m)*Real.sqrt (f x)))+(fun _ => m^2) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply]
    nlinarith [Real.sq_sqrt (h0 x)]
  rw [E] at N
  change 0 ≤ ∫ x, (f x - (2*m)*Real.sqrt (f x)) + m^2 ∂P at N
  have IA : Integrable (fun x => f x - (2*m)*Real.sqrt (f x)) P := I.sub (K.const_mul _)
  rw [integral_add IA (integrable_const _),integral_sub I (K.const_mul _),integral_const_mul,integral_const] at N
  simp [Measure.real] at N
  have H : m^2 ≤ ∫ x, f x ∂P := by change 0 ≤ _ - (2*m)*m + m^2 at N; nlinarith
  exact Real.le_sqrt_of_sq_le H

theorem cg_sign_sum_clip_integrable {ι τ : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d) (R : ℝ)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (μ : Vec d) (f : ι → Bool) :
    Integrable (fun y : ι → Vec d =>
      cgSignMax T hne (fun i t => cgRobustClippedSq R (inner ℝ (u t) (y i-μ))) f)
      (Measure.pi fun _ : ι => P) := by
  let G (t : τ) (y : ι → Vec d) :=
    ∑ i,cgSign (f i)*cgRobustClippedSq R (inner ℝ (u t) (y i-μ))
  have M (t : τ) : Measurable (G t) := by
    have H : Continuous (G t) := by unfold G cgRobustClippedSq; fun_prop
    exact H.measurable
  have B (t : τ) (y : ι → Vec d) : |G t y| ≤ (Fintype.card ι : ℝ)*R^2 := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : ι, R^2 := by
        apply Finset.sum_le_sum
        intro i _
        have L : |cgSign (f i)| = 1 := by cases f i <;> norm_num [cgSign]
        rw [abs_mul,L,one_mul,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
        exact min_le_right _ _
      _ = _ := by simp
  change Integrable (fun y => T.sup' hne (fun t => G t y)) _
  have ms : Measurable (fun y => T.sup' hne (fun t => G t y)) := by
    have E : (fun y => T.sup' hne (fun t => G t y)) = T.sup' hne G := by
      funext y
      rw [Finset.sup'_apply]
    rw [E]
    exact Finset.measurable_sup' hne (fun t _ => M t)
  apply (integrable_const ((Fintype.card ι : ℝ)*R^2)).mono' ms.aestronglyMeasurable
  filter_upwards with y
  obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup' hne (fun t => G t y)
  rw [Real.norm_eq_abs,eq]
  exact B t y

theorem cg_robust_clipped_expected_complexity {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d)
    (R C : ℝ) (R0 : 0 ≤ R) (C0 : 0 ≤ C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P) :
    (∫ y : ι → Vec d, (Fintype.card (ι → Bool) : ℝ)⁻¹ *
      (∑ f : ι → Bool, cgSignMax T hne
        (fun i t => cgRobustClippedSq R (inner ℝ (u t) (y i-popMean P))) f)
      ∂(Measure.pi fun _ : ι => P)) ≤
      (2*R*C)*Real.sqrt ((Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P)) := by
  let Q : Measure (ι → Vec d) := Measure.pi fun _ : ι => P
  let H : (ι → Vec d) → ℝ := fun y => ∑ i, ‖y i-popMean P‖^2
  let b := 2*R*C
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have V (i : ι) : Integrable (fun y : ι → Vec d => ‖y i-popMean P‖^2) Q := by
    have M := hP.1.sub (memLp_const (popMean P))
    have I := (memLp_two_iff_integrable_sq_norm M.aestronglyMeasurable).mp M
    exact (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable I
  have HI : Integrable H Q := integrable_finsetSum _ (fun i _ => V i)
  have H0 y : 0 ≤ H y := by unfold H; positivity
  have HS : Integrable (fun y => Real.sqrt (H y)) Q := by
    apply (HI.add (integrable_const 1)).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable HI.1)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply]
    nlinarith [Real.sq_sqrt (H0 y),sq_nonneg (Real.sqrt (H y) - 1)]
  have sumH : (∫ y,H y ∂Q) = (Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P) := by
    unfold H
    rw [integral_finsetSum _ (fun i _ => V i)]
    have E (i : ι) : (∫ y : ι → Vec d, ‖y i-popMean P‖^2 ∂Q) =
        ∫ z,‖z-popMean P‖^2 ∂P := by
      have Eeval := measurePreserving_eval (fun _ : ι => P) i
      have Ms : Measurable (fun z : Vec d => ‖z-popMean P‖^2) := by fun_prop
      calc
        _ = ∫ z,‖z-popMean P‖^2 ∂(Q.map (Function.eval i)) :=
          (integral_map Eeval.measurable.aemeasurable Ms.aestronglyMeasurable).symm
        _ = _ := by
          have Eq : Q.map (Function.eval i) = P := Eeval.map_eq
          rw [Eq]
    simp only [E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have IR :
      Integrable (fun y : ι → Vec d => (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        (∑ f : ι → Bool, cgSignMax T hne
          (fun i t => cgRobustClippedSq R (inner ℝ (u t) (y i-popMean P))) f)) Q :=
    (integrable_finsetSum _ (fun f _ => cg_sign_sum_clip_integrable T hne u R P (popMean P) f)).const_mul _
  calc
    _ ≤ ∫ y,b*Real.sqrt (H y) ∂Q := integral_mono IR (HS.const_mul b) (fun y =>
      cg_robust_clipped_signed_complexity T hne u (fun i => y i-popMean P) R C R0 C0 dir)
    _ = b*(∫ y,Real.sqrt (H y) ∂Q) := integral_const_mul ..
    _ ≤ _ := by
      rw [← sumH]
      exact mul_le_mul_of_nonneg_left (cg_integral_sqrt_le_sqrt_integral Q H HI H0) b0

end CondGeoVerif.Supplement
end ReplayedModule23

-- CGFollowupRobustSymmetrization
section ReplayedModule24
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

def cgSignNeg (ι : Type*) : Equiv.Perm (ι → Bool) where
  toFun := fun f i => !(f i)
  invFun := fun f i => !(f i)
  left_inv := fun f => by funext i; simp
  right_inv := fun f => by funext i; simp

set_option maxHeartbeats 1500000 in
/-- Symmetrization for a finite collection of integrable sample scores. -/
theorem cg_robust_finite_symmetrization {ι τ X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (T : Finset τ) (hne : T.Nonempty)
    (g : ι → τ → X → ℝ) (gm : ∀ i t, Measurable (g i t))
    (gi : ∀ i t, Integrable (g i t) P) :
    let Q := Measure.pi fun _ : ι => P
    (∫ y : ι → X, T.sup' hne (fun t => ∑ i,(g i t (y i) - (∫ x,g i t x ∂P))) ∂Q) ≤
      2*((Fintype.card (ι → Bool) : ℝ)⁻¹ *
        (∫ y : ι → X, ∑ f : ι → Bool, cgSignMax T hne (fun i t => g i t (y i)) f ∂Q)) := by
  intro Q
  let G (p : (ι → X) × (ι → X)) := T.sup' hne (fun t => ∑ i,(g i t (p.1 i)-g i t (p.2 i)))
  let R (f : ι → Bool) (y : ι → X) := cgSignMax T hne (fun i t => g i t (y i)) f
  let D (f : ι → Bool) (p : (ι → X) × (ι → X)) :=
    T.sup' hne (fun t => ∑ i,cgSign (f i)*(g i t (p.1 i)-g i t (p.2 i)))
  have VI i t : Integrable (fun y : ι → X => g i t (y i)) Q :=
    (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable (gi i t)
  have IR f : Integrable (R f) Q := by
    exact cg_integrable_finset_sup Q T hne _ (fun t _ =>
      integrable_finsetSum _ (fun i _ => (VI i t).const_mul _))
  have ID f : Integrable (D f) (Q.prod Q) := by
    exact cg_integrable_finset_sup _ T hne _ (fun t _ =>
      integrable_finsetSum _ (fun i _ =>
        (((VI i t).comp_fst (ν:=Q)).sub ((VI i t).comp_snd (μ:=Q))).const_mul _))
  have base := cg_robust_ghost_jensen P T hne g gi
  apply base.trans
  change (∫ p,G p ∂(Q.prod Q)) ≤ _
  let k := (Fintype.card (ι → Bool) : ℝ)
  have K : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  have E f : (∫ p,G p ∂(Q.prod Q)) = ∫ p,D f p ∂(Q.prod Q) :=
    cg_robust_ghost_sup_sign_invariant P T hne g gm f
  have F (f : ι → Bool) :
      (∫ p,G p ∂(Q.prod Q)) ≤ (∫ y,R f y ∂Q) + (∫ y,R (cgSignNeg ι f) y ∂Q) := by
    rw [E f]
    have I₁ : Integrable (fun p : (ι → X) × (ι → X) => R f p.1) (Q.prod Q) := (IR f).comp_fst Q
    have I₂ : Integrable (fun p : (ι → X) × (ι → X) => R (cgSignNeg ι f) p.2) (Q.prod Q) :=
      (IR _).comp_snd Q
    have L : (∫ p,D f p ∂(Q.prod Q)) ≤ ∫ p,R f p.1 + R (cgSignNeg ι f) p.2 ∂(Q.prod Q) := by
      apply integral_mono (ID f) (I₁.add I₂)
      intro p
      apply Finset.sup'_le
      intro t ht
      simp only [mul_sub,Finset.sum_sub_distrib]
      have a : ∑ i,cgSign (f i)*g i t (p.1 i) ≤ R f p.1 := Finset.le_sup'
        (fun t => ∑ i,cgSign (f i)*g i t (p.1 i)) ht
      have b : ∑ i,cgSign ((cgSignNeg ι f) i)*g i t (p.2 i) ≤ R (cgSignNeg ι f) p.2 :=
        Finset.le_sup' (fun t => ∑ i,cgSign ((cgSignNeg ι f) i)*g i t (p.2 i)) ht
      have flip (i : ι) : cgSign ((cgSignNeg ι f) i) = -cgSign (f i) := cgSign_not (f i)
      simp only [flip,neg_mul,Finset.sum_neg_distrib] at b
      change ((∑ i,cgSign (f i)*g i t (p.1 i)) - (∑ i,cgSign (f i)*g i t (p.2 i))) ≤
        R f p.1 + R (cgSignNeg ι f) p.2
      simpa only [sub_eq_add_neg] using add_le_add a b
    rw [integral_add I₁ I₂] at L
    rw [cg_integral_comp_preserving _ _ _ (measurePreserving_fst (μ:=Q) (ν:=Q)) _ (IR f).1,
      cg_integral_comp_preserving _ _ _ (measurePreserving_snd (μ:=Q) (ν:=Q)) _ (IR _).1] at L
    exact L
  have S := Finset.sum_le_sum (s:=(Finset.univ : Finset (ι → Bool))) (fun f _ => F f)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib] at S
  rw [Equiv.sum_comp (cgSignNeg ι) (fun f => ∫ y,R f y ∂Q)] at S
  change k*(∫ p,G p ∂(Q.prod Q)) ≤ (∑ f,∫ y,R f y ∂Q)+(∑ f,∫ y,R f y ∂Q) at S
  rw [← integral_finsetSum _ (fun f _ => IR f)] at S
  apply le_of_mul_le_mul_left _ K
  change k*(∫ p,G p ∂(Q.prod Q)) ≤ k*(2*(k⁻¹*(∫ y,∑ f,R f y ∂Q)))
  have Qeq : k*(2*(k⁻¹*(∫ y,∑ f,R f y ∂Q))) =
      (∫ y,∑ f,R f y ∂Q)+(∫ y,∑ f,R f y ∂Q) := by
    field_simp [K.ne']; ring
  exact Qeq ▸ S

end CondGeoVerif.Supplement
end ReplayedModule24

-- CGFollowupRobustClippedDeviation
section ReplayedModule25
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgClippedScore {d : ℕ} (R : ℝ) (u μ x : Vec d) : ℝ :=
  cgRobustClippedSq R (inner ℝ u (x-μ))

/-- The expected centered supremum needed by the clipped empirical-process
argument, for a finite collection of directions. -/
theorem cg_robust_clipped_expected_deviation {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d)
    (R C : ℝ) (R0 : 0 ≤ R) (C0 : 0 ≤ C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P) :
    let Q := Measure.pi fun _ : ι => P
    let g := fun t => cgClippedScore R (u t) (popMean P)
    (∫ y : ι → Vec d, T.sup' hne (fun t => ∑ i,(g t (y i) - (∫ x,g t x ∂P))) ∂Q) ≤
      (4*R*C)*Real.sqrt ((Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P)) := by
  intro Q g
  have Gm (t : τ) : Measurable (g t) := by
    have H : Continuous (g t) := by unfold g cgClippedScore cgRobustClippedSq; fun_prop
    exact H.measurable
  have Gi (t : τ) : Integrable (g t) P := (cg_robust_clipped_sq_integral_moments P hP (u t) R).1
  have S := cg_robust_finite_symmetrization P T hne (fun _ : ι => g) (fun _ => Gm) (fun _ => Gi)
  have I := cg_robust_clipped_expected_complexity (ι:=ι) T hne u R C R0 C0 dir P hP
  apply S.trans
  rw [← integral_const_mul]
  have H := mul_le_mul_of_nonneg_left I (show (0:ℝ) ≤ 2 by norm_num)
  exact H.trans_eq (by ring)

end CondGeoVerif.Supplement
end ReplayedModule25

-- CGFollowupRobustSelfBounding
section ReplayedModule26
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Deleting one nonnegative capped contribution cannot increase the maximum
score; the sum of all deletion sensitivities is at most the maximum itself.
This is the deterministic input to a self-bounding concentration proof. -/
theorem cg_robust_max_score_self_bounding {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset τ) (hne : T.Nonempty) (x : ι → τ → ℝ) (M : ℝ) (M0 : 0 ≤ M)
    (lo : ∀ i t, t ∈ T → 0 ≤ x i t) (hi : ∀ i t, t ∈ T → x i t ≤ M) :
    let Z := T.sup' hne (fun t => ∑ i,x i t)
    let Zdel := fun i : ι => T.sup' hne (fun t => ∑ j ∈ (Finset.univ : Finset ι).erase i,x j t)
    (∀ i, 0 ≤ Z-Zdel i ∧ Z-Zdel i ≤ M) ∧
      (∑ i, (Z-Zdel i)) ≤ Z ∧ (∑ i, (Z-Zdel i)^2) ≤ M*Z := by
  intro Z Zdel
  classical
  obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup' hne (fun t => ∑ i,x i t)
  have Zopt : Z = ∑ i,x i t := eq
  have K (i : ι) : Z-Zdel i ≤ x i t := by
    have H := Finset.le_sup'
      (fun t => ∑ j ∈ (Finset.univ : Finset ι).erase i,x j t) ht
    have Eq : (∑ j ∈ (Finset.univ : Finset ι).erase i,x j t) + x i t = ∑ j,x j t :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    change _ ≤ Zdel i at H
    rw [Zopt]
    linarith
  have K0 (i : ι) : 0 ≤ Z-Zdel i := by
    apply sub_nonneg.mpr
    apply Finset.sup'_le
    intro v hv
    have H := Finset.le_sup' (fun t => ∑ i,x i t) hv
    have Eq : (∑ j ∈ (Finset.univ : Finset ι).erase i,x j v) + x i v = ∑ j,x j v :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    change _ ≤ Z at H
    linarith [lo i v hv]
  have L : ∑ i,(Z-Zdel i) ≤ Z := (Finset.sum_le_sum (fun i _ => K i)).trans_eq Zopt.symm
  have U (i : ι) : Z-Zdel i ≤ M := (K i).trans (hi i t ht)
  refine ⟨fun i => ⟨K0 i,U i⟩,L,?_⟩
  calc
    _ ≤ ∑ i,M*(Z-Zdel i) := by
      exact Finset.sum_le_sum (fun i _ => by nlinarith [mul_nonneg (K0 i) (sub_nonneg.mpr (U i))])
    _ = M*(∑ i,(Z-Zdel i)) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left L M0

end CondGeoVerif.Supplement
end ReplayedModule26

-- CGFollowupRobustClippedMaxMean
section ReplayedModule27
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

/-- Combined mean bound and deterministic sensitivity for a clipped
second-moment process. This does not yet assert a high-probability bound. -/
theorem cg_robust_clipped_max_mean {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d)
    (R C : ℝ) (R0 : 0 ≤ R) (C0 : 0 ≤ C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P) :
    let Q := Measure.pi fun _ : ι => P
    let g := fun t => cgClippedScore R (u t) (popMean P)
    let Z (y : ι → Vec d) := T.sup' hne (fun t => ∑ i,g t (y i))
    let Zdel (y : ι → Vec d) (i : ι) :=
      T.sup' hne (fun t => ∑ j ∈ (Finset.univ : Finset ι).erase i,g t (y j))
    (∫ y,Z y ∂Q) ≤ (Fintype.card ι : ℝ)*C^2 +
      (4*R*C)*Real.sqrt ((Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P)) ∧
    ∀ y, (∀ i, 0 ≤ Z y-Zdel y i ∧ Z y-Zdel y i ≤ R^2) ∧
      (∑ i, (Z y-Zdel y i)) ≤ Z y ∧
      (∑ i, (Z y-Zdel y i)^2) ≤ R^2*Z y := by
  intro Q g Z Zdel
  have Gi (t : τ) : Integrable (g t) P := (cg_robust_clipped_sq_integral_moments P hP (u t) R).1
  have ge (t : τ) (ht : t ∈ T) : (∫ x,g t x ∂P) ≤ C^2 :=
    (cg_robust_clipped_sq_integral_moments P hP (u t) R).2.2.1.trans
      (pow_le_pow_left₀ (norm_nonneg _) (dir t ht) 2)
  let A (t : τ) (y : ι → Vec d) := ∑ i,g t (y i)
  let B (t : τ) (y : ι → Vec d) := ∑ i,(g t (y i)-(∫ z,g t z ∂P))
  let M := (Fintype.card ι : ℝ)*C^2
  let G (y : ι → Vec d) := T.sup' hne (fun t => B t y)
  have ain i t : Integrable (fun y : ι → Vec d => g t (y i)) Q :=
    (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable (Gi t)
  have ZA : Integrable Z Q :=
    cg_integrable_finset_sup Q T hne A (fun t _ => integrable_finsetSum _ (fun i _ => ain i t))
  have GA : Integrable G Q := cg_integrable_finset_sup Q T hne B (fun t _ =>
    integrable_finsetSum _ (fun i _ => (ain i t).sub (integrable_const _)))
  constructor
  · have H := cg_robust_clipped_expected_deviation (ι:=ι) T hne u R C R0 C0 dir P hP
    have mez : ∀ y, Z y ≤ M+G y := by
      intro y
      apply Finset.sup'_le
      intro t ht
      have A : (∑ i,g t (y i)) = B t y + (Fintype.card ι : ℝ)*(∫ z,g t z ∂P) := by
        dsimp [B]
        simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
      rw [A,add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left (ge t ht) (by positivity))
        (Finset.le_sup' (fun t => B t y) ht)
    have D := integral_mono ZA ((integrable_const M).add GA) mez
    change (∫ y,Z y ∂Q) ≤ ∫ y,M+G y ∂Q at D
    rw [integral_add (integrable_const M) GA,integral_const] at D
    simp [Measure.real] at D
    exact D.trans (add_le_add (le_refl M) H)
  · intro y
    refine cg_robust_max_score_self_bounding T hne (fun i t => g t (y i)) (R^2)
      (sq_nonneg _) ?_ ?_
    · intro i t ht
      exact le_min (sq_nonneg _) (sq_nonneg _)
    · intro i t ht
      exact min_le_right _ _

end CondGeoVerif.Supplement
end ReplayedModule27

-- CGFollowupRobustClippedTail
section ReplayedModule28
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators ENNReal RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Uniform clipped-square concentration over any finite set of directions.
The error bound has no dependence on the number of directions tested. -/
theorem cg_robust_clipped_tail_finite {τ : Type*} {d : ℕ} (T : Finset τ) (hne : T.Nonempty)
    (u : τ → Vec d) (R C : ℝ) (Rp : 0 < R) (C0 : 0 ≤ C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P)
    (n : ℕ) (q : ℝ) (qp : 0 < q) :
    let Q := Measure.pi fun _ : Fin n => P
    let B := (n:ℝ)*C^2+(4*R*C)*Real.sqrt ((n:ℝ)*(∫ z,‖z-popMean P‖^2 ∂P))
    Q {z | (Real.exp 1-1)*B+R^2*Real.log (1/q) ≤
      T.sup' hne (fun t => ∑ i : Fin n,cgClippedScore R (u t) (popMean P) (z i))} ≤
      ENNReal.ofReal q := by
  intro Q B
  let X := Fin n → Vec d
  let c := R^2
  have cp : 0 < c := sq_pos_of_pos Rp
  let g := fun t => cgClippedScore R (u t) (popMean P)
  let A (z : X) := T.sup' hne (fun t => ∑ i : Fin n,g t (z i))
  let D (i : Fin n) (z : X) :=
    T.sup' hne (fun t => ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,g t (z j))
  let Z (z : X) := A z/c
  let Zd (i : Fin n) (z : X) := D i z/c
  have Gm t : Measurable (g t) := by
    have H : Continuous (g t) := by unfold g cgClippedScore cgRobustClippedSq; fun_prop
    exact H.measurable
  have raw (S : Finset (Fin n)) :
      Measurable (fun z : X => T.sup' hne (fun t => ∑ i ∈ S,g t (z i))) := by
    have H := Finset.measurable_sup' hne
      (f:=fun t (z : X) => ∑ i ∈ S,g t (z i))
      (fun t _ => Finset.measurable_sum S (fun i _ => (Gm t).comp (measurable_pi_apply i)))
    convert H using 1
    funext z; rw [Finset.sup'_apply]
  have Zm : Measurable Z := (raw Finset.univ).div_const c
  have Zdm i : Measurable (Zd i) := (raw (Finset.univ.erase i)).div_const c
  have Gb t v : 0 ≤ g t v ∧ g t v ≤ c := ⟨le_min (sq_nonneg _) (sq_nonneg _),min_le_right _ _⟩
  have Zb z : 0 ≤ Z z ∧ Z z ≤ (n:ℝ) := by
    have A0 : 0 ≤ A z := by
      obtain ⟨t,ht⟩ := hne
      exact (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (Gb t (z i)).1)).trans
        (Finset.le_sup' (fun t => ∑ i : Fin n,g t (z i)) ht)
    refine ⟨div_nonneg A0 cp.le,?_⟩
    change A z / c ≤ _
    rw [div_le_iff₀ cp]
    apply Finset.sup'_le
    intro t _
    exact (Finset.sum_le_sum (fun i _ => (Gb t (z i)).2)).trans_eq (by simp)
  have inv i z v : Zd i (Function.update z i v) = Zd i z := by
    unfold Zd D
    congr 2
    funext t
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have H := cg_robust_clipped_max_mean (ι:=Fin n) T hne u R C Rp.le C0 dir P hP
  have HA : (∫ z,A z ∂Q) ≤ B := by simpa only [Fintype.card_fin] using H.1
  have localD i z : 0 ≤ Z z-Zd i z ∧ Z z-Zd i z ≤ 1 := by
    have L := (H.2 z).1 i
    dsimp [Z,Zd]
    rw [← sub_div]
    exact ⟨div_nonneg L.1 cp.le,(div_le_iff₀ cp).mpr (by simpa only [one_mul] using L.2)⟩
  have sumD z : (∑ i, (Z z-Zd i z)) ≤ Z z := by
    dsimp [Z,Zd]
    simp_rw [← sub_div]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (H.2 z).2.1 cp.le
  have tail := cg_self_bounding_tail_one P n Z Zd n (Nat.cast_nonneg _) Zm Zdm Zb inv localD sumD q qp
  apply (measure_mono ?_).trans tail
  intro z hz
  change (Real.exp 1-1)*B+c*Real.log (1/q) ≤ A z at hz
  change (Real.exp 1-1)*(∫ v,Z v ∂Q)+Real.log (1/q) ≤ Z z
  have EZ : (∫ v,Z v ∂Q) ≤ B/c := by
    dsimp [Z]
    rw [integral_div]
    exact div_le_div_of_nonneg_right HA cp.le
  apply (add_le_add (mul_le_mul_of_nonneg_left EZ (sub_nonneg.mpr (Real.one_le_exp (by norm_num))))
    (le_refl _)).trans
  dsimp [Z]
  rw [le_div_iff₀ cp]
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ cp.ne',mul_comm (Real.log (1/q)) c]
  exact hz

end CondGeoVerif.Supplement
end ReplayedModule28

-- CGFollowupRobustDenseTail
section ReplayedModule29
open MeasureTheory Set Finset DoubleCorrRME TopologicalSpace
open scoped BigOperators ENNReal
namespace CondGeoVerif.Supplement

/-- A cardinality-free finite-class bound extends through a countable dense
subclass whenever the score is continuous in the index. Strict exceedance
allows the dense approximation to preserve the same threshold. -/
theorem cg_dense_tail_from_finite {X U : Type*} [MeasurableSpace X] [TopologicalSpace U]
    [SeparableSpace U] [Nonempty U] (P : Measure X) (F : U → X → ℝ)
    (fm : ∀ u, Measurable (F u)) (fc : ∀ x, Continuous (fun u => F u x))
    (b : ℝ) (p : ℝ≥0∞)
    (h : ∀ (T : Finset ℕ) (hne : T.Nonempty) (u : ℕ → U),
      P {x | b ≤ T.sup' hne (fun i => F (u i) x)} ≤ p) :
    MeasurableSet {x | ∃ u, b < F u x} ∧ P {x | ∃ u, b < F u x} ≤ p := by
  let u := TopologicalSpace.denseSeq U
  have ud : DenseRange u := TopologicalSpace.denseRange_denseSeq U
  let A (n : ℕ) : Set X := {x | ∃ i < n+1, b < F (u i) x}
  have E : {x | ∃ v, b < F v x} = ⋃ n, A n := by
    ext x; constructor
    · rintro ⟨v,hv⟩
      have O : IsOpen {v | b < F v x} := isOpen_lt continuous_const (fc x)
      obtain ⟨i,hi⟩ := ud.exists_mem_open O (⟨v,hv⟩ : {v | b < F v x}.Nonempty)
      exact Set.mem_iUnion.mpr ⟨i,i,Nat.lt_succ_self i,hi⟩
    · intro hx
      obtain ⟨n,i,hi,hu⟩ := Set.mem_iUnion.mp hx
      exact ⟨u i,hu⟩
  have Amono : Monotone A := by
    intro m n hmn
    intro x hx
    obtain ⟨i,hi,hu⟩ := hx
    exact ⟨i,lt_of_lt_of_le hi (Nat.succ_le_succ hmn),hu⟩
  have Am (n : ℕ) : MeasurableSet (A n) := by
    have H : A n = ⋃ i : Fin (n+1), {x | b < F (u i) x} := by
      ext x; constructor
      · rintro ⟨i,hi,hu⟩
        exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hu⟩
      · intro hx
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
        exact ⟨i,i.isLt,hi⟩
    rw [H]
    exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const (fm _))
  have Ap n : P (A n) ≤ p := by
    let T := Finset.range (n+1)
    have hT : T.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    apply (measure_mono ?_).trans (h T hT u)
    rintro x ⟨i,hi,hu⟩
    exact hu.le.trans (Finset.le_sup' (fun i => F (u i) x) (Finset.mem_range.mpr hi))
  rw [E]
  exact ⟨MeasurableSet.iUnion Am, by rw [Amono.measure_iUnion]; exact iSup_le Ap⟩

theorem cg_robust_clipped_tail_ball {d : ℕ} (R C : ℝ) (Rp : 0 < R) (C0 : 0 ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P)
    (n : ℕ) (q : ℝ) (qp : 0 < q) :
    let Q := Measure.pi fun _ : Fin n => P
    let B := (n:ℝ)*C^2+(4*R*C)*Real.sqrt ((n:ℝ)*(∫ z,‖z-popMean P‖^2 ∂P))
    let S := {z : Fin n → Vec d | ∃ u : Vec d, ‖u‖ ≤ C ∧
      (Real.exp 1-1)*B+R^2*Real.log (1/q) < ∑ i : Fin n,cgClippedScore R u (popMean P) (z i)}
    MeasurableSet S ∧ Q S ≤ ENNReal.ofReal q := by
  intro Q B S
  let U := {u : Vec d // ‖u‖ ≤ C}
  letI : Nonempty U := ⟨⟨0,by simpa using C0⟩⟩
  let F (u : U) (x : Fin n → Vec d) := ∑ i,cgClippedScore R u.1 (popMean P) (x i)
  have fC x : Continuous (fun u : U => F u x) := by
    have H : Continuous (fun u : Vec d => ∑ i : Fin n,cgClippedScore R u (popMean P) (x i)) := by
      unfold cgClippedScore cgRobustClippedSq; fun_prop
    exact H.comp continuous_subtype_val
  have fM (u : U) : Measurable (F u) := by
    let v : Vec d := u.1
    have H : Continuous (fun z : Fin n → Vec d => ∑ i : Fin n,cgClippedScore R v (popMean P) (z i)) := by
      unfold cgClippedScore cgRobustClippedSq; fun_prop
    exact H.measurable
  let b := (Real.exp 1-1)*B+R^2*Real.log (1/q)
  have bound (T : Finset ℕ) (hne : T.Nonempty) (u : ℕ → U) :
      Q {x | b ≤ T.sup' hne (fun i => F (u i) x)} ≤ ENNReal.ofReal q :=
    cg_robust_clipped_tail_finite T hne (fun i => (u i).1) R C Rp C0 (fun i _ => (u i).2) P hP n q qp
  have H := cg_dense_tail_from_finite Q F fM fC b (ENNReal.ofReal q) bound
  have E : S = {x | ∃ u : U, b < F u x} := by
    ext x; constructor
    · rintro ⟨u,h,s⟩; exact ⟨⟨u,h⟩,s⟩
    · rintro ⟨u,h⟩; exact ⟨u.1,u.2,h⟩
  rwa [← E] at H

end CondGeoVerif.Supplement
end ReplayedModule29

-- CGFollowupRobustEntropyTilt
section ReplayedModule30
open MeasureTheory
namespace CondGeoVerif.Supplement

/-- Variational entropy bound for the cost observed under an exponential
tilt. All integrability assumptions are explicit. -/
theorem cg_entropy_tilt_cost {X : Type*} [MeasurableSpace X] (P : Measure X)
    (w c : X → ℝ) (s : ℝ)
    (wp : ∀ x, 0 < w x) (wi : Integrable w P)
    (wli : Integrable (fun x => w x*Real.log (w x)) P)
    (wci : Integrable (fun x => w x*c x) P)
    (ci : Integrable (fun x => Real.exp (s*c x)) P)
    (mp : 0 < ∫ x,w x ∂P) (vp : 0 < ∫ x,Real.exp (s*c x) ∂P) :
    s*(∫ x,w x*c x ∂P) ≤
      cgMeasureEntropy P w + (∫ x,w x ∂P)*Real.log (∫ x,Real.exp (s*c x) ∂P) := by
  let m := ∫ x,w x ∂P
  let v := ∫ x,Real.exp (s*c x) ∂P
  have E : (fun x => w x*(Real.log (w x)-Real.log (Real.exp (s*c x)))) =
      (fun x => w x*Real.log (w x)) - (fun x => s*(w x*c x)) := by
    funext x
    simp only [Pi.sub_apply,Real.log_exp]
    ring
  have I : Integrable (fun x => w x*(Real.log (w x)-Real.log (Real.exp (s*c x)))) P := by
    rw [E]
    exact wli.sub (wci.const_mul s)
  have H := cg_integral_log_sum P w (fun x => Real.exp (s*c x)) wp (fun x => Real.exp_pos _) wi ci I mp vp
  rw [E] at H
  change m*(Real.log m-Real.log v) ≤
    ∫ x,w x*Real.log (w x)-s*(w x*c x) ∂P at H
  rw [integral_sub wli (wci.const_mul s),integral_const_mul] at H
  unfold cgMeasureEntropy
  change _ ≤ (∫ x,w x*Real.log (w x) ∂P) - m*Real.log m+m*Real.log v
  nlinarith

theorem cg_entropy_weak_absorb (e m wc B L v s : ℝ) (mp : 0 < m) (vp : 0 < v)
    (s2 : 4*s^2 ≤ v) (B0 : 0 ≤ B) (L0 : 0 ≤ L)
    (energy : e ≤ 2*s^2*(wc+B*m))
    (tilt : v*wc ≤ e + m*L) :
    e ≤ (4*s^2)*(B + L/v)*m := by
  have P₁ := mul_le_mul_of_nonneg_left energy vp.le
  have P₂ := mul_le_mul_of_nonneg_left tilt (by positivity : 0 ≤ 2*s^2)
  have P₃ : (v-2*s^2)*e ≤ (2*s^2)*(v*B+L)*m := by nlinarith
  by_cases e0 : 0 ≤ e
  · have P₄ : (v/2)*e ≤ (v-2*s^2)*e :=
      mul_le_mul_of_nonneg_right (by linarith) e0
    apply le_of_mul_le_mul_left _ (by positivity : 0 < v/2)
    have E : (v/2)*((4*s^2)*(B+L/v)*m) = (2*s^2)*(v*B+L)*m := by
      field_simp [vp.ne']
      <;> ring
    rw [E]
    exact P₄.trans P₃
  · exact (le_of_not_ge e0).trans (by positivity)

end CondGeoVerif.Supplement
end ReplayedModule30

-- CGFollowupRobustLogJensen
section ReplayedModule31
open MeasureTheory
namespace CondGeoVerif.Supplement

theorem cg_integral_log_le_log_integral {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (W : X → ℝ) (W0 : ∀ x, 0 < W x)
    (WI : Integrable W P) (LI : Integrable (fun x => Real.log (W x)) P)
    (mp : 0 < ∫ x,W x ∂P) :
    (∫ x,Real.log (W x) ∂P) ≤ Real.log (∫ x,W x ∂P) := by
  let m := ∫ x,W x ∂P
  have P₁ x : Real.log (W x)-Real.log m ≤ W x/m-1 := by
    have H := Real.log_le_sub_one_of_pos (div_pos (W0 x) mp)
    rwa [Real.log_div (W0 x).ne' mp.ne'] at H
  have A : Integrable (fun x => Real.log (W x)-Real.log m) P := LI.sub (integrable_const _)
  have B : Integrable (fun x => W x/m-1) P := (WI.div_const _).sub (integrable_const _)
  have L := integral_mono A B P₁
  rw [integral_sub LI (integrable_const _),integral_sub (WI.div_const _) (integrable_const _),
    integral_div,integral_const,integral_const] at L
  simp [Measure.real] at L
  change _ ≤ m/m-1+Real.log m at L
  have mz : m ≠ 0 := mp.ne'
  rw [div_self mz,sub_self,zero_add] at L
  exact L

end CondGeoVerif.Supplement
end ReplayedModule31

-- CGFollowupRobustEntropyReplacement
section ReplayedModule32
open MeasureTheory
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- One-sided replacement entropy bound for e^V. The comparison variable is
an independent copy under the same law, and only positive replacements enter. -/
theorem cg_entropy_replacement_one {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (V : X → ℝ) (M : ℝ) (M0 : 0 ≤ M)
    (Vm : Measurable V) (Vb : ∀ x, |V x| ≤ M) :
    cgMeasureEntropy P (fun x => Real.exp (V x)) ≤
      ∫ p : X × X, Real.exp (V p.1) * (max 0 (V p.1 - V p.2))^2 ∂(P.prod P) := by
  let W x := Real.exp (V x)
  let A := Real.exp M
  have A0 : 0 ≤ A := (Real.exp_pos _).le
  have Wm : Measurable W := Vm.exp
  have W0 x : 0 < W x := Real.exp_pos _
  have Wb x : W x ≤ A := Real.exp_le_exp.mpr ((le_abs_self _).trans (Vb x))
  have VI := cg_integrable_real_of_abs_bound P V M Vm Vb
  have WI := cg_integrable_real_of_abs_bound P W A Wm (fun x => by
    rw [abs_of_pos (W0 x)]; exact Wb x)
  have WV : Integrable (fun x => W x*V x) P := by
    refine cg_integrable_real_of_abs_bound P _ (A*M) (Wm.mul Vm) (fun x => ?_)
    rw [abs_mul,abs_of_pos (W0 x)]
    exact mul_le_mul (Wb x) (Vb x) (abs_nonneg _) A0
  let m := ∫ x,W x ∂P
  have mp : 0 < m := by
    have H := cg_integral_real_mem_Icc P W (Real.exp (-M)) A Wm (fun x =>
      ⟨Real.exp_le_exp.mpr ((neg_le_neg (Vb x)).trans (neg_abs_le _)),Wb x⟩)
    exact (Real.exp_pos _).trans_le H.1
  have J := cg_integral_log_le_log_integral P W W0 WI
    (by simpa only [W,Real.log_exp] using VI) mp
  simp only [W,Real.log_exp] at J
  change (∫ x,V x ∂P) ≤ Real.log m at J
  let d (p : X × X) := V p.1-V p.2
  let F (p : X × X) := W p.1*d p
  let H (p : X × X) := if 0 ≤ d p then (W p.1-W p.2)*d p else 0
  let G (p : X × X) := W p.1*(max 0 (d p))^2
  let Q := P.prod P
  have dm : Measurable d := (Vm.comp measurable_fst).sub (Vm.comp measurable_snd)
  have dB p : |d p| ≤ 2*M :=
    (abs_sub _ _).trans ((add_le_add (Vb _) (Vb _)).trans_eq (by ring))
  have FI : Integrable F Q := by
    refine cg_integrable_real_of_abs_bound Q _ (A*(2*M)) ((Wm.comp measurable_fst).mul dm) (fun p => ?_)
    rw [show F p = W p.1*d p by rfl,abs_mul,abs_of_pos (W0 p.1)]
    exact mul_le_mul (Wb _) (dB _) (abs_nonneg _) A0
  have HI : Integrable H Q := by
    have HM : Measurable H := (((Wm.comp measurable_fst).sub (Wm.comp measurable_snd)).mul dm).ite
      (measurableSet_le measurable_const dm) measurable_const
    refine cg_integrable_real_of_abs_bound Q _ ((2*A)*(2*M)) HM (fun p => ?_)
    by_cases h : 0 ≤ d p
    · simp only [H,if_pos h,abs_mul]
      have B : |W p.1-W p.2| ≤ 2*A := by
        apply (abs_sub _ _).trans
        rw [abs_of_pos (W0 _),abs_of_pos (W0 _)]
        linarith [Wb p.1,Wb p.2]
      exact mul_le_mul B (dB _) (abs_nonneg _) (by positivity)
    · simp only [H,if_neg h,abs_zero]
      positivity
  have GI : Integrable G Q := by
    refine cg_integrable_real_of_abs_bound Q _ (A*(2*M)^2)
      ((Wm.comp measurable_fst).mul ((measurable_const.max dm).pow_const 2)) (fun p => ?_)
    have Mx : max 0 (d p) ≤ 2*M := max_le (by positivity) ((le_abs_self _).trans (dB _))
    rw [show G p = W p.1*(max 0 (d p))^2 by rfl,abs_of_nonneg (mul_nonneg (W0 _).le (sq_nonneg _))]
    exact mul_le_mul (Wb _) (pow_le_pow_left₀ (le_max_left _ _) Mx 2) (sq_nonneg _) A0
  have FX : (∫ p,F p ∂Q) = (∫ x,W x*V x ∂P) - m*(∫ x,V x ∂P) := by
    have E : F = (fun p : X × X => W p.1*V p.1) - (fun p : X × X => W p.1*V p.2) := by
      funext p; simp [F,d,mul_sub]
    rw [E]
    have IA : Integrable (fun p : X × X => W p.1*V p.1) Q := WV.comp_fst P
    have IB : Integrable (fun p : X × X => W p.1*V p.2) Q := WI.mul_prod VI
    change (∫ p, W p.1*V p.1-W p.1*V p.2 ∂Q) = _
    rw [integral_sub IA IB]
    rw [cg_integral_comp_preserving _ _ _ (measurePreserving_fst (μ:=P) (ν:=P)) _ WV.1,
      integral_prod_mul]
  have Ent : cgMeasureEntropy P W ≤ ∫ p,F p ∂Q := by
    rw [FX]
    unfold cgMeasureEntropy
    simp only [W,Real.log_exp]
    change _ - m*Real.log m ≤ _ - m*(∫ x,V x ∂P)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left J mp.le) _
  have sw : MeasurePreserving (Prod.swap : X × X → X × X) Q Q := Measure.measurePreserving_swap
  have integralSymm : (∫ p,F p ∂Q) = ∫ p,H p ∂Q := by
    have FI' : Integrable (fun p => F p.swap) Q := sw.integrable_comp_of_integrable FI
    have HI' : Integrable (fun p => H p.swap) Q := sw.integrable_comp_of_integrable HI
    have Es : (∫ p,F p + F p.swap ∂Q) = ∫ p,H p + H p.swap ∂Q := by
      apply integral_congr_ae
      filter_upwards with p
      have E : d p.swap = -d p := by simp [d,Prod.swap]
      by_cases Z : 0 ≤ d p
      · by_cases T : 0 ≤ d p.swap
        · have d0 : d p=0 := by linarith
          simp [H,F,E,d0]
        · simp only [H,if_pos Z,if_neg T,F,E,Prod.fst_swap,Prod.snd_swap]
          ring
      · have T : 0 ≤ d p.swap := by rw [E]; exact neg_nonneg.mpr (le_of_not_ge Z)
        simp only [H,if_pos T,if_neg Z,F,E,Prod.fst_swap,Prod.snd_swap]
        ring
    rw [integral_add FI FI',integral_add HI HI',
      cg_integral_comp_preserving _ _ _ sw F FI.1,
      cg_integral_comp_preserving _ _ _ sw H HI.1] at Es
    linarith
  apply Ent.trans
  rw [integralSymm]
  apply integral_mono HI GI
  intro p
  by_cases Z : 0 ≤ d p
  · have eq : W p.2 = W p.1*Real.exp (-(d p)) := by
      dsimp [W,d]; rw [← Real.exp_add]; congr 1; ring
    have L : 1-Real.exp (-(d p)) ≤ d p := by linarith [Real.add_one_le_exp (-(d p))]
    simp only [H,if_pos Z,G,max_eq_right Z]
    rw [eq,← mul_one_sub]
    have K := mul_le_mul_of_nonneg_left L (W0 p.1).le
    nlinarith [mul_le_mul_of_nonneg_right K Z]
  · simp only [H,if_neg Z,G,max_eq_left (le_of_not_ge Z),zero_pow (by decide : (2:ℕ)≠0),mul_zero,le_refl]

end CondGeoVerif.Supplement
end ReplayedModule32

-- CGFollowupRobustReplacementTensor
section ReplayedModule33
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_entropy_replacement_tensor {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) (V : (Fin n → X) → ℝ)
    (M : ℝ) (M0 : 0 ≤ M) (Vm : Measurable V) (Vb : ∀ z, |V z| ≤ M) :
    let Q := Measure.pi fun _ : Fin n => P
    cgMeasureEntropy Q (fun z => Real.exp (V z)) ≤
      ∫ z, Real.exp (V z) * (∑ i, ∫ x,(max 0 (V z - V (Function.update z i x)))^2 ∂P) ∂Q := by
  intro Q
  let W z := Real.exp (V z)
  let a := Real.exp (-M)
  let b := Real.exp M
  have ap : 0 < a := Real.exp_pos _
  have bp : 0 < b := Real.exp_pos _
  have Wm : Measurable W := Vm.exp
  have Wb z : a ≤ W z ∧ W z ≤ b := by
    refine ⟨Real.exp_le_exp.mpr ?_,Real.exp_le_exp.mpr ((le_abs_self _).trans (Vb z))⟩
    exact (neg_le_neg (Vb z)).trans (neg_abs_le _)
  let φ (i : Fin n) (z : Fin n → X) (x : X) :=
    W z*(max 0 (V z-V (Function.update z i x)))^2
  have Φ i : Measurable (fun p : (Fin n → X) × X => φ i p.1 p.2) := by
    exact (Wm.comp measurable_fst).mul
      ((measurable_const.max ((Vm.comp measurable_fst).sub (Vm.comp (cg_measurable_update_pair i)))).pow_const 2)
  have Φb i z x : 0 ≤ φ i z x ∧ φ i z x ≤ b*(2*M)^2 := by
    have dB : max 0 (V z-V (Function.update z i x)) ≤ 2*M := by
      apply max_le (by positivity)
      exact (le_abs_self _).trans ((abs_sub _ _).trans
        ((add_le_add (Vb z) (Vb _)).trans_eq (by ring)))
    exact ⟨mul_nonneg (Real.exp_pos _).le (sq_nonneg _),
      mul_le_mul (Wb z).2 (pow_le_pow_left₀ (le_max_left _ _) dB 2) (sq_nonneg _) bp.le⟩
  let F (i : Fin n) (z : Fin n → X) := ∫ x,φ i z x ∂P
  have φI i z : Integrable (φ i z) P := by
    refine cg_integrable_real_of_abs_bound P _ (b*(2*M)^2)
      ((Φ i).comp (measurable_const.prodMk measurable_id)) (fun x => ?_)
    rw [abs_of_nonneg (Φb i z x).1]
    exact (Φb i z x).2
  have Fm i : Measurable (F i) := (Φ i).stronglyMeasurable.integral_prod_right' (ν:=P) |>.measurable
  have FI i : Integrable (F i) Q := by
    refine cg_integrable_real_of_abs_bound Q _ (b*(2*M)^2) (Fm i) (fun z => ?_)
    have R := cg_integral_real_mem_Icc P (φ i z) 0 (b*(2*M)^2)
      ((Φ i).comp (measurable_const.prodMk measurable_id)) (Φb i z)
    exact (abs_of_nonneg R.1).trans_le R.2
  have E i z : cgMeasureEntropy P (fun x => W (Function.update z i x)) ≤
      ∫ x,F i (Function.update z i x) ∂P := by
    let Vz := fun x => V (Function.update z i x)
    have H := cg_entropy_replacement_one P Vz M M0
      (Vm.comp ((cg_measurable_update_pair i).comp (measurable_const.prodMk measurable_id)))
      (fun x => Vb _)
    change cgMeasureEntropy P (fun x => Real.exp (Vz x)) ≤ _ at H
    apply H.trans_eq
    let K (p : X × X) :=
      Real.exp (Vz p.1)*(max 0 (Vz p.1 - Vz p.2))^2
    have Eq (p : X × X) : K p = φ i (Function.update z i p.1) p.2 := by
      unfold K φ Vz W
      rw [Function.update_idem]
    have Km : Measurable K := by
      have E : K = fun p => φ i (Function.update z i p.1) p.2 := funext Eq
      rw [E]
      exact (Φ i).comp (((cg_measurable_update_pair i).comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    have KI := cg_integrable_real_of_abs_bound (P.prod P) K (b*(2*M)^2) Km (fun p => by
      rw [Eq,abs_of_nonneg (Φb i _ _).1]; exact (Φb i _ _).2)
    change (∫ p,K p ∂(P.prod P)) = _
    rw [integral_prod K KI]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y => Eq (x,y)))
  have EI i : Integrable (fun z : Fin n → X =>
      cgMeasureEntropy P (fun x => W (Function.update z i x))) Q :=
    cg_entropy_parameter_integrable P Q _ a b ap bp (Wm.comp (cg_measurable_update_pair i))
      (fun p => Wb _)
  have RI i : Integrable (fun z : Fin n → X => ∫ x,F i (Function.update z i x) ∂P) Q :=
    ((cg_independent_resample_preserving P i).integrable_comp_of_integrable (FI i)).integral_prod_left
  calc
    _ ≤ ∑ i,∫ z,cgMeasureEntropy P (fun x => W (Function.update z i x)) ∂Q :=
      cg_entropy_fin_tensor_bounded P a b ap bp n W Wm Wb
    _ ≤ ∑ i,∫ z,∫ x,F i (Function.update z i x) ∂P ∂Q :=
      Finset.sum_le_sum (fun i _ => integral_mono (EI i) (RI i) (E i))
    _ = ∑ i,∫ z,F i z ∂Q :=
      Finset.sum_congr rfl (fun i _ => cg_integral_resample P i (F i) (FI i))
    _ = ∫ z,∑ i,F i z ∂Q := (integral_finsetSum _ (fun i _ => FI i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [F,φ,integral_const_mul,Finset.mul_sum,W]

end CondGeoVerif.Supplement
end ReplayedModule33

-- CGFollowupRobustWeakHerbst
section ReplayedModule34
open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1300000 in
/-- Scalar Herbst inequality. The derivative control of F(t)/t is integrated
on the positive half-line, then the secant limit at zero is used. -/
theorem cg_robust_local_herbst_scalar (F F' : ℝ → ℝ) (a : ℝ) (atZero : F 0=0)
    (diff : ∀ t,HasDerivAt F (F' t) t)
    (t : ℝ) (tp : 0 < t)
    (energy : ∀ s,0 < s → s≤t → s*F' s-F s≤a*s^2) :
    F t ≤ F' 0*t + a*t^2 := by
  let G (s : ℝ) := F s/s-a*s
  let DG (s : ℝ) := (F' s*s-F s)/s^2-a
  have B (s : ℝ) (sp : 0 < s) : HasDerivAt G (DG s) s := by
    simpa only [G,DG,id, Pi.div_def, Pi.sub_def,mul_one] using
      (((diff s).div (hasDerivAt_id s) sp.ne').sub ((hasDerivAt_id s).const_mul a))
  have ant : AntitoneOn G (Ioc 0 t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (0:ℝ) t)
    · exact fun s hs => (B s hs.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun s hs => (B s hs.1).hasDerivWithinAt
    · rw [interior_Ioc]
      intro s hs
      have Q : 0 < s := hs.1
      apply sub_nonpos.mpr
      exact (div_le_iff₀ (sq_pos_of_pos Q)).mpr (by simpa [mul_comm] using energy s Q hs.2.le)
  have lim1 : Tendsto (fun s => F s/s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (F' 0)) := by
    have H := (hasDerivAt_iff_tendsto_slope.mp (diff 0))
    rw [slope_fun_def_field,atZero] at H
    simp only [sub_zero] at H
    apply H.mono_left
    apply nhdsWithin_mono
    intro x hx
    exact (ne_of_gt hx.1)
  have lim2 : Tendsto (fun s : ℝ => a*s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℝ => a*s) 0 :=
      continuousAt_const.mul continuousAt_id
    have E : Tendsto (fun s : ℝ => a*s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (a*0)) := H.continuousWithinAt
    simpa only [mul_zero] using E
  have lim : Tendsto G (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (F' 0)) := by
    simpa only [G,sub_zero] using lim1.sub lim2
  haveI : NeBot (𝓝[Set.Ioo (0:ℝ) t] 0) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo tp.ne]
    exact ⟨le_rfl,tp.le⟩
  have bound : G t ≤ F' 0 :=
    ge_of_tendsto lim (eventually_mem_nhdsWithin.mono (fun s hs => ant ⟨hs.1,hs.2.le⟩ ⟨tp,le_rfl⟩ hs.2.le))
  have J : F t/t ≤ F' 0+a*t := by dsimp [G] at bound; linarith
  have K := (div_le_iff₀ tp).mp J
  nlinarith


set_option maxHeartbeats 1500000 in
/-- A signed bounded statistic concentrates through one-sided replacements
whose total squared cost is dominated by a second, exponentially bounded statistic. -/
theorem cg_robust_weak_log_mgf {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) (Z U : (Fin n → X) → ℝ)
    (M N v B L : ℝ) (M0 : 0 ≤ M) (N0 : 0 ≤ N) (vp : 0 < v) (B0 : 0 ≤ B) (L0 : 0 ≤ L)
    (Zm : Measurable Z) (Um : Measurable U) (Zb : ∀ z, |Z z| ≤ M)
    (Ub : ∀ z, |U z| ≤ N)
    (G : ∀ z, (∑ i, ∫ x,(max 0 (Z z-Z (Function.update z i x)))^2 ∂P) ≤
      2*(U z+B))
    (UL : (∫ z,Real.exp (v*U z) ∂(Measure.pi fun _ : Fin n => P)) ≤ Real.exp L)
    (t : ℝ) (tp : 0 < t) (tv : 4*t^2 ≤ v) :
    let Q := Measure.pi fun _ : Fin n => P
    Real.log (mgf Z Q t) ≤ (∫ z,Z z ∂Q)*t + (4*(B+L/v))*t^2 := by
  intro Q
  let m := mgf Z Q
  let dm t := ∫ z,Z z * Real.exp (t*Z z) ∂Q
  let f t := Real.log (m t)
  let df t := dm t/(m t)
  have exI (F : (Fin n → X) → ℝ) (K : ℝ) (Fm : Measurable F) (Fb : ∀ z, |F z| ≤ K)
      (s : ℝ) : Integrable (fun z => Real.exp (s*F z)) Q := by
    refine cg_integrable_real_of_abs_bound Q _ (Real.exp (|s| * K))
      ((measurable_const (a:=s)).mul Fm).exp (fun z => ?_)
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Fb z) (abs_nonneg _))
  have expSet : integrableExpSet Z Q = Set.univ := by ext s; simp [integrableExpSet,exI Z M Zm Zb]
  have mp s : 0 < m s := mgf_pos (exI Z M Zm Zb s)
  have Dm s : HasDerivAt m (dm s) s := hasDerivAt_mgf (by rw [expSet,interior_univ]; trivial)
  have Df s : HasDerivAt f (df s) s := (Dm s).log (mp s).ne'
  have F0 : f 0 = 0 := by simp [f,m,mgf_zero]
  have d0 : df 0 = ∫ z,Z z ∂Q := by simp [df,dm,m,mgf_zero]
  have energy s (sp : 0 < s) (st : s≤t) : s*df s-f s ≤ (4*(B+L/v))*s^2 := by
    let W z := Real.exp (s*Z z)
    let e := cgMeasureEntropy Q W
    let I := ∫ z,W z*U z ∂Q
    have WI : Integrable W Q := exI Z M Zm Zb s
    have Wm : Measurable W := ((measurable_const (a:=s)).mul Zm).exp
    have Wb z : |W z| ≤ Real.exp (s*M) := by
      exact (abs_of_pos (Real.exp_pos _)).trans_le
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Zb z)) sp.le))
    have WIU : Integrable (fun z => W z*U z) Q := by
      refine cg_integrable_real_of_abs_bound Q _ (Real.exp (s*M)*N) (Wm.mul Um) (fun z => ?_)
      rw [abs_mul]
      exact mul_le_mul (Wb z) (Ub z) (abs_nonneg _) (Real.exp_pos _).le
    have WL : Integrable (fun z => W z*Real.log (W z)) Q := by
      refine cg_integrable_real_of_abs_bound Q _ (Real.exp (s*M)*(s*M))
        (Wm.mul Wm.log) (fun z => ?_)
      simp only [W,Real.log_exp,abs_mul,abs_of_pos sp] at *
      exact mul_le_mul (by simpa only [abs_of_pos (Real.exp_pos _)] using Wb z)
        (mul_le_mul_of_nonneg_left (Zb z) sp.le) (by positivity) (Real.exp_pos _).le
    have logU : Real.log (∫ z,Real.exp (v*U z) ∂Q) ≤ L := by
      have vu : 0 < ∫ z,Real.exp (v*U z) ∂Q := mgf_pos (exI U N Um Ub v)
      simpa only [Real.log_exp] using Real.log_le_log vu UL
    have til := cg_entropy_tilt_cost Q W U v (fun _ => Real.exp_pos _) WI WL WIU
      (exI U N Um Ub v) (mp s) (mgf_pos (exI U N Um Ub v))
    have tilt : v*I ≤ e+m s*L := til.trans
      (add_le_add (le_refl e) (mul_le_mul_of_nonneg_left logU (mp s).le))
    have Vb z : |s*Z z| ≤ s*M := by rw [abs_mul,abs_of_pos sp]; gcongr; exact Zb z
    have raw := cg_entropy_replacement_tensor P n (fun z => s*Z z) (s*M)
      (by positivity) (measurable_const.mul Zm) Vb
    let g (i : Fin n) (z : Fin n → X) := ∫ x, (max 0 (Z z-Z (Function.update z i x)))^2 ∂P
    have gI i z : Integrable (fun x => (max 0 (Z z-Z (Function.update z i x)))^2) P := by
      refine cg_integrable_real_of_abs_bound P _ ((2*M)^2) ?_ (fun x => ?_)
      · exact (measurable_const.max (measurable_const.sub (Zm.comp
          ((cg_measurable_update_pair i).comp (measurable_const.prodMk measurable_id))))).pow_const 2
      · rw [abs_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (le_max_left _ _) _ 2
        apply max_le (by positivity)
        exact (le_abs_self _).trans ((abs_sub _ _).trans
          ((add_le_add (Zb z) (Zb _)).trans_eq (by ring)))
    have gMeas i : Measurable (g i) := by
      have H : Measurable (fun p : (Fin n → X) × X =>
          (max 0 (Z p.1-Z (Function.update p.1 i p.2)))^2) :=
        (measurable_const.max ((Zm.comp measurable_fst).sub
          (Zm.comp (cg_measurable_update_pair i)))).pow_const 2
      exact H.stronglyMeasurable.integral_prod_right' (ν:=P) |>.measurable
    have gBounds i z : 0 ≤ g i z ∧ g i z ≤ (2*M)^2 := by
      refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
      have H := integral_mono (gI i z) (integrable_const ((2*M)^2)) (fun x => ?_)
      · simpa [Measure.real] using H
      · apply pow_le_pow_left₀ (le_max_left _ _) _ 2
        apply max_le (by positivity)
        exact (le_abs_self _).trans ((abs_sub _ _).trans
          ((add_le_add (Zb z) (Zb _)).trans_eq (by ring)))
    let h z := W z*(s^2*(∑ i,g i z))
    have hInt : Integrable h Q := by
      refine cg_integrable_real_of_abs_bound Q _
        (Real.exp (s*M)*(s^2*((n:ℝ)*(2*M)^2))) (Wm.mul
          (measurable_const.mul (Finset.measurable_sum _ (fun i _ => gMeas i)))) (fun z => ?_)
      dsimp [h]
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2*(∑ i,g i z))]
      · apply mul_le_mul (Wb z) _ (by positivity) (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (Finset.sum_le_sum (fun i _ => (gBounds i z).2)).trans_eq (by simp)
      all_goals exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun i _ => (gBounds i z).1))
    have rawEq z : Real.exp (s*Z z) *
        (∑ i, ∫ x,(max 0 (s*Z z-s*Z (Function.update z i x)))^2 ∂P) = h z := by
      change Real.exp (s*Z z) * _ = Real.exp (s*Z z) * _
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold g
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_sub]
      have E : max 0 (s*(Z z-Z (Function.update z i x))) =
          s*max 0 (Z z-Z (Function.update z i x)) := by
        rw [mul_max_of_nonneg _ _ sp.le,mul_zero]
      rw [E,mul_pow]
    have en : e ≤ 2*s^2*(I+B*m s) := by
      apply raw.trans
      simp_rw [rawEq]
      have H := integral_mono hInt
        ((WIU.add (WI.const_mul B)).const_mul (2*s^2)) (fun z => ?_)
      · rw [integral_const_mul] at H
        simp only [Pi.add_apply] at H
        rw [integral_add WIU (WI.const_mul B),integral_const_mul] at H
        exact H
      · have J := mul_le_mul_of_nonneg_left (G z) (by positivity : 0 ≤ W z*s^2)
        change W z*(s^2*(∑ i,g i z)) ≤ (2*s^2)*(W z*U z+B*W z)
        nlinarith only [J]
    have E := cg_entropy_weak_absorb e (m s) I B L v s (mp s) vp
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le st 2) (by norm_num : (0:ℝ)≤4)).trans tv)
      B0 L0 en tilt
    have ew : e = s*dm s - m s*f s := by
      unfold e cgMeasureEntropy
      change _ - m s * f s = _
      congr 1
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [W,Real.log_exp]
      ring
    rw [ew] at E
    have K : (s*df s-f s)*(m s) ≤ ((4*(B+L/v))*s^2)*(m s) := by
      have J : df s*m s=dm s := div_mul_cancel₀ _ (mp s).ne'
      rw [sub_mul,mul_assoc,J]
      nlinarith only [E] 
    exact le_of_mul_le_mul_right K (mp s)
  simpa only [d0,f] using cg_robust_local_herbst_scalar f df (4*(B+L/v)) F0 Df t tp energy

end CondGeoVerif.Supplement
end ReplayedModule34

-- CGFollowupRobustScoreMGF
section ReplayedModule35
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Exponential moment of the maximum of bounded nonnegative additive scores. -/
theorem cg_robust_max_score_mgf {τ X : Type*} [MeasurableSpace X] (T : Finset τ) (hne : T.Nonempty)
    (g : τ → X → ℝ) (P : Measure X) [IsProbabilityMeasure P] (n : ℕ) (c : ℝ)
    (cp : 0 < c) (Gm : ∀ t, Measurable (g t)) (Gb : ∀ t v, 0 ≤ g t v ∧ g t v ≤ c) :
    let Q := Measure.pi fun _ : Fin n => P
    let A (z : Fin n → X) := T.sup' hne (fun t => ∑ i : Fin n,g t (z i))
    (∫ z, Real.exp (c⁻¹*A z) ∂Q) ≤ Real.exp (((∫ z,A z ∂Q)/c)*(Real.exp 1-1)) := by
  intro Q A
  let D (i : Fin n) (z : Fin n → X) :=
    T.sup' hne (fun t => ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,g t (z j))
  let Z (z : Fin n → X) := A z/c
  let Zd (i : Fin n) (z : Fin n → X) := D i z/c
  have raw (S : Finset (Fin n)) :
      Measurable (fun z : Fin n → X => T.sup' hne (fun t => ∑ i ∈ S,g t (z i))) := by
    have H := Finset.measurable_sup' hne
      (f:=fun t (z : Fin n → X) => ∑ i ∈ S,g t (z i))
      (fun t _ => Finset.measurable_sum S (fun i _ => (Gm t).comp (measurable_pi_apply i)))
    convert H using 1
    funext z; rw [Finset.sup'_apply]
  have Zm : Measurable Z := (raw Finset.univ).div_const c
  have Zdm i : Measurable (Zd i) := (raw (Finset.univ.erase i)).div_const c
  have Zb z : 0 ≤ Z z ∧ Z z ≤ (n:ℝ) := by
    have A0 : 0 ≤ A z := by
      obtain ⟨t,ht⟩ := hne
      exact (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (Gb t (z i)).1)).trans
        (Finset.le_sup' (fun t => ∑ i : Fin n,g t (z i)) ht)
    refine ⟨div_nonneg A0 cp.le,?_⟩
    change A z / c ≤ _
    rw [div_le_iff₀ cp]
    apply Finset.sup'_le
    intro t _
    exact (Finset.sum_le_sum (fun i _ => (Gb t (z i)).2)).trans_eq (by simp)
  have inv i z v : Zd i (Function.update z i v) = Zd i z := by
    unfold Zd D
    congr 2
    funext t
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

  have H (z : Fin n → X) := cg_robust_max_score_self_bounding T hne
    (fun i t => g t (z i)) c cp.le (fun i t _ => (Gb t _).1) (fun i t _ => (Gb t _).2)
  have localD i z : 0 ≤ Z z-Zd i z ∧ Z z-Zd i z ≤ 1 := by
    have L := (H z).1 i
    dsimp [Z,Zd]
    rw [← sub_div]
    exact ⟨div_nonneg L.1 cp.le,(div_le_iff₀ cp).mpr (by simpa only [one_mul] using L.2)⟩
  have sumD z : (∑ i, (Z z-Zd i z)) ≤ Z z := by
    dsimp [Z,Zd]
    simp_rw [← sub_div]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (H z).2.1 cp.le

  have K := cg_self_bounding_mgf P n Z Zd n (Nat.cast_nonneg _) Zm Zdm Zb inv localD sumD 1 (by norm_num)
  simpa only [one_mul,Z,div_eq_inv_mul,integral_const_mul] using K

end CondGeoVerif.Supplement
end ReplayedModule35

-- CGFollowupRobustLipschitzComplexity
section ReplayedModule36
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

/-- Finite-class signed complexity of the clipped square projections on any
deterministic data. The bound depends on total norm-square, not class size. -/
theorem cg_robust_lipschitz_signed_complexity {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d) (x : ι → Vec d)
    (ψ : ℝ → ℝ) (L C : ℝ) (L0 : 0 ≤ L) (C0 : 0 ≤ C)
    (lip : ∀ a b, |ψ a - ψ b| ≤ L * |a-b|) (dir : ∀ t ∈ T, ‖u t‖ ≤ C) :
    (Fintype.card (ι → Bool) : ℝ)⁻¹ *
      (∑ f : ι → Bool, cgSignMax T hne
        (fun i t => ψ (inner ℝ (u t) (x i))) f) ≤
      (L*C)*Real.sqrt (∑ i, ‖x i‖^2) := by
  let k := (Fintype.card (ι → Bool) : ℝ)
  have K : 0 ≤ k⁻¹ := by dsimp [k]; positivity
  have H := cg_sign_contraction T hne (fun i t => inner ℝ (u t) (x i))
    (fun _ => ψ) L (fun _ => lip)
  have supBound (f : ι → Bool) :
      cgSignMax T hne (fun i t => L*inner ℝ (u t) (x i)) f ≤
        (L*C)*‖∑ i, cgSign (f i) • x i‖ := by
    unfold cgSignMax
    apply Finset.sup'_le
    intro t ht
    let y := ∑ i,cgSign (f i) • x i
    have I : ∑ i,cgSign (f i)*(L*inner ℝ (u t) (x i)) =
        L*inner ℝ (u t) y := by
      unfold y
      simp only [inner_sum,real_inner_smul_right,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [I]
    calc
      _ ≤ L*(‖u t‖*‖y‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) L0
      _ ≤ L*(C*‖y‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (dir t ht) (norm_nonneg _)) L0
      _ = _ := by dsimp [y]; ring
  change k⁻¹ * _ ≤ (L*C)*_
  calc
    _ ≤ k⁻¹ * (∑ f, cgSignMax T hne (fun i t => L*inner ℝ (u t) (x i)) f) :=
      mul_le_mul_of_nonneg_left H K
    _ ≤ k⁻¹ * (∑ f : ι → Bool, (L*C)*‖∑ i,cgSign (f i) • x i‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun f _ => supBound f)) K
    _ = (L*C)*(k⁻¹ * ∑ f : ι → Bool, ‖∑ i,cgSign (f i) • x i‖) := by
      rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cg_rademacher_first_moment x) (mul_nonneg L0 C0)

theorem cg_sign_sum_lip_integrable {ι τ : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d)
    (ψ : ℝ → ℝ) (ψm : Continuous ψ) (M : ℝ) (ψb : ∀ a, |ψ a| ≤ M)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (μ : Vec d) (f : ι → Bool) :
    Integrable (fun y : ι → Vec d =>
      cgSignMax T hne (fun i t => ψ (inner ℝ (u t) (y i-μ))) f)
      (Measure.pi fun _ : ι => P) := by
  let G (t : τ) (y : ι → Vec d) :=
    ∑ i,cgSign (f i)*ψ (inner ℝ (u t) (y i-μ))
  have Gmeas (t : τ) : Measurable (G t) := by
    have H : Continuous (G t) := by unfold G; fun_prop
    exact H.measurable
  have B (t : τ) (y : ι → Vec d) : |G t y| ≤ (Fintype.card ι : ℝ)*M := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : ι, M := by
        apply Finset.sum_le_sum
        intro i _
        have L : |cgSign (f i)| = 1 := by cases f i <;> norm_num [cgSign]
        rw [abs_mul,L,one_mul]
        exact ψb _
      _ = _ := by simp
  change Integrable (fun y => T.sup' hne (fun t => G t y)) _
  have ms : Measurable (fun y => T.sup' hne (fun t => G t y)) := by
    have E : (fun y => T.sup' hne (fun t => G t y)) = T.sup' hne G := by
      funext y
      rw [Finset.sup'_apply]
    rw [E]
    exact Finset.measurable_sup' hne (fun t _ => Gmeas t)
  apply (integrable_const ((Fintype.card ι : ℝ)*M)).mono' ms.aestronglyMeasurable
  filter_upwards with y
  obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup' hne (fun t => G t y)
  rw [Real.norm_eq_abs,eq]
  exact B t y

theorem cg_robust_lipschitz_expected_complexity {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d)
    (ψ : ℝ → ℝ) (ψm : Continuous ψ) (M L C : ℝ) (ψb : ∀ a, |ψ a| ≤ M) (L0 : 0 ≤ L)
    (lip : ∀ a b, |ψ a - ψ b| ≤ L * |a-b|) (C0 : 0 ≤ C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P) :
    (∫ y : ι → Vec d, (Fintype.card (ι → Bool) : ℝ)⁻¹ *
      (∑ f : ι → Bool, cgSignMax T hne
        (fun i t => ψ (inner ℝ (u t) (y i-popMean P))) f)
      ∂(Measure.pi fun _ : ι => P)) ≤
      (L*C)*Real.sqrt ((Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P)) := by
  let Q : Measure (ι → Vec d) := Measure.pi fun _ : ι => P
  let H : (ι → Vec d) → ℝ := fun y => ∑ i, ‖y i-popMean P‖^2
  let b := L*C
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  have V (i : ι) : Integrable (fun y : ι → Vec d => ‖y i-popMean P‖^2) Q := by
    have M := hP.1.sub (memLp_const (popMean P))
    have I := (memLp_two_iff_integrable_sq_norm M.aestronglyMeasurable).mp M
    exact (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable I
  have HI : Integrable H Q := integrable_finsetSum _ (fun i _ => V i)
  have H0 y : 0 ≤ H y := by unfold H; positivity
  have HS : Integrable (fun y => Real.sqrt (H y)) Q := by
    apply (HI.add (integrable_const 1)).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable HI.1)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply]
    nlinarith [Real.sq_sqrt (H0 y),sq_nonneg (Real.sqrt (H y) - 1)]
  have sumH : (∫ y,H y ∂Q) = (Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P) := by
    unfold H
    rw [integral_finsetSum _ (fun i _ => V i)]
    have E (i : ι) : (∫ y : ι → Vec d, ‖y i-popMean P‖^2 ∂Q) =
        ∫ z,‖z-popMean P‖^2 ∂P := by
      have Eeval := measurePreserving_eval (fun _ : ι => P) i
      have Ms : Measurable (fun z : Vec d => ‖z-popMean P‖^2) := by fun_prop
      calc
        _ = ∫ z,‖z-popMean P‖^2 ∂(Q.map (Function.eval i)) :=
          (integral_map Eeval.measurable.aemeasurable Ms.aestronglyMeasurable).symm
        _ = _ := by
          have Eq : Q.map (Function.eval i) = P := Eeval.map_eq
          rw [Eq]
    simp only [E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have IR :
      Integrable (fun y : ι → Vec d => (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        (∑ f : ι → Bool, cgSignMax T hne
          (fun i t => ψ (inner ℝ (u t) (y i-popMean P))) f)) Q :=
    (integrable_finsetSum _ (fun f _ => cg_sign_sum_lip_integrable T hne u ψ ψm M ψb P (popMean P) f)).const_mul _
  calc
    _ ≤ ∫ y,b*Real.sqrt (H y) ∂Q := integral_mono IR (HS.const_mul b) (fun y =>
      cg_robust_lipschitz_signed_complexity T hne u (fun i => y i-popMean P) ψ L C L0 C0 lip dir)
    _ = b*(∫ y,Real.sqrt (H y) ∂Q) := integral_const_mul ..
    _ ≤ _ := by
      rw [← sumH]
      exact mul_le_mul_of_nonneg_left (cg_integral_sqrt_le_sqrt_integral Q H HI H0) b0


end CondGeoVerif.Supplement
end ReplayedModule36

-- CGFollowupRobustSignedScore
section ReplayedModule37
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal
namespace CondGeoVerif.Supplement

noncomputable def cgRobustMaxScore {ι τ X : Type*} [Fintype ι]
    (T : Finset τ) (hne : T.Nonempty) (g : τ → X → ℝ) (z : ι → X) : ℝ :=
  T.sup' hne (fun t => ∑ i,g t (z i))

theorem cg_robust_max_score_measurable {ι τ X : Type*} [Fintype ι] [MeasurableSpace X]
    (T : Finset τ) (hne : T.Nonempty) (g : τ → X → ℝ) (Gm : ∀ t, Measurable (g t)) :
    Measurable (cgRobustMaxScore (ι:=ι) T hne g) := by
  convert Finset.measurable_sup' hne (f:=fun t (z : ι → X) => ∑ i,g t (z i))
    (fun t _ => Finset.measurable_sum _ (fun i _ => (Gm t).comp (measurable_pi_apply i))) using 1
  funext z; rw [Finset.sup'_apply]; rfl

theorem cg_robust_max_score_abs_bound {ι τ X : Type*} [Fintype ι]
    (T : Finset τ) (hne : T.Nonempty) (g : τ → X → ℝ) (R : ℝ)
    (Gb : ∀ t x, |g t x| ≤ R) (z : ι → X) :
    |cgRobustMaxScore T hne g z| ≤ (Fintype.card ι : ℝ)*R := by
  obtain ⟨t, ht, E⟩ := Finset.exists_mem_eq_sup' hne (fun t => ∑ i,g t (z i))
  dsimp [cgRobustMaxScore]
  rw [E]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun i _ => Gb t (z i))).trans_eq (by simp))

theorem cg_robust_replacement_square_bound {τ X : Type*} [MeasurableSpace X]
    (T : Finset τ) (hne : T.Nonempty) (g : τ → X → ℝ) (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) (R V : ℝ)
    (Gm : ∀ t, Measurable (g t)) (Gb : ∀ t x, |g t x| ≤ R)
    (GV : ∀ t ∈ T, (∫ x,(g t x)^2 ∂P) ≤ V)
    (z : Fin n → X) :
    let Z := cgRobustMaxScore (ι:=Fin n) T hne g
    let U := cgRobustMaxScore (ι:=Fin n) T hne (fun t x => (g t x)^2)
    (∑ i, ∫ x,(max 0 (Z z-Z (Function.update z i x)))^2 ∂P) ≤ 2*(U z+(n:ℝ)*V) := by
  classical
  intro Z U
  have Zm := cg_robust_max_score_measurable (ι:=Fin n) T hne g Gm
  have Zb := cg_robust_max_score_abs_bound (ι:=Fin n) T hne g R Gb
  obtain ⟨t, ht, E⟩ := Finset.exists_mem_eq_sup' hne (fun t => ∑ i,g t (z i))
  have J i x : max 0 (Z z-Z (Function.update z i x)) ≤ |g t (z i)-g t x| := by
    refine max_le (abs_nonneg _) ?_
    have H := Finset.le_sup' (fun t => ∑ j : Fin n,g t (Function.update z i x j)) ht
    change (∑ j : Fin n,g t (Function.update z i x j)) ≤ Z (Function.update z i x) at H
    have H' : (∑ j : Fin n,g t (Function.update z i x j)) =
        (∑ j : Fin n,g t (z j)) - g t (z i) + g t x := by
      have K₁ := Finset.sum_erase_add Finset.univ (fun j : Fin n => g t (Function.update z i x j))
        (Finset.mem_univ i)
      have K₂ := Finset.sum_erase_add Finset.univ (fun j : Fin n => g t (z j)) (Finset.mem_univ i)
      have Q : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,g t (Function.update z i x j) =
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,g t (z j) :=
        Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
      rw [Q,Function.update_self] at K₁
      linarith
    have EE : Z z = ∑ i,g t (z i) := E
    rw [H'] at H
    rw [EE]
    exact (by linarith : (∑ j,g t (z j)) - Z (Function.update z i x) ≤ g t (z i)-g t x).trans
      (le_abs_self _)
  have I t : Integrable (fun x => (g t x)^2) P := by
    refine cg_integrable_real_of_abs_bound P _ (R^2) ((Gm t).pow_const _) (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Gb t x) 2
  have Q (i : Fin n) : (∫ x,(max 0 (Z z-Z (Function.update z i x)))^2 ∂P) ≤
      2*((g t (z i))^2+V) := by
    have Dm : Measurable (fun x => (max 0 (Z z-Z (Function.update z i x)))^2) :=
      (measurable_const.max (measurable_const.sub (Zm.comp
          ((cg_measurable_update_pair i).comp (measurable_const.prodMk measurable_id))))).pow_const 2
    have Dj x : (max 0 (Z z-Z (Function.update z i x)))^2 ≤
        2*((g t (z i))^2+(g t x)^2) := by
      refine (pow_le_pow_left₀ (le_max_left _ _) (J i x) 2).trans ?_
      rw [sq_abs]
      nlinarith [sq_nonneg (g t (z i)+g t x)]
    have DI : Integrable (fun x => (max 0 (Z z-Z (Function.update z i x)))^2) P := by
      refine cg_integrable_real_of_abs_bound P _ (4*R^2) Dm (fun x => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      refine (Dj x).trans ?_
      have A (a : X) : (g t a)^2 ≤ R^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Gb t a) 2
      linarith [A x,A (z i)]
    have A := integral_mono DI (((integrable_const ((g t (z i))^2)).add (I t)).const_mul 2) Dj
    rw [integral_const_mul] at A
    simp only [Pi.add_apply] at A
    rw [integral_add (integrable_const _) (I t),integral_const] at A
    simp [Measure.real] at A
    linarith [GV t ht]
  apply (Finset.sum_le_sum (fun i _ => Q i)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Finset.le_sup' (fun t => ∑ i : Fin n,(g t (z i))^2) ht) (le_refl _)) (by norm_num)

end CondGeoVerif.Supplement
end ReplayedModule37

-- CGFollowupRobustSignedTail
section ReplayedModule38
open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_robust_max_signed_tail {τ X : Type*} [MeasurableSpace X]
    (T : Finset τ) (hne : T.Nonempty) (g : τ → X → ℝ) (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) (R V E H q : ℝ)
    (Rp : 0 < R) (V0 : 0 ≤ V) (H0 : 0 ≤ H) (qp : 0 < q)
    (Gm : ∀ t, Measurable (g t)) (Gb : ∀ t x, |g t x| ≤ R)
    (GV : ∀ t ∈ T, (∫ x,(g t x)^2 ∂P) ≤ V)
    (ZE : (∫ z, cgRobustMaxScore (ι:=Fin n) T hne g z ∂(Measure.pi fun _ : Fin n => P)) ≤ E)
    (UE : (∫ z, cgRobustMaxScore (ι:=Fin n) T hne (fun t x => (g t x)^2) z
      ∂(Measure.pi fun _ : Fin n => P)) ≤ H) :
    let Q := Measure.pi fun _ : Fin n => P
    let A := 4*((n:ℝ)*V + H*(Real.exp 1-1))
    Q {z | E + A/(2*R) + 2*R*Real.log (1/q) ≤ cgRobustMaxScore (ι:=Fin n) T hne g z}
      ≤ ENNReal.ofReal q := by
  intro Q A
  let t := (2*R)⁻¹
  let v := (R^2)⁻¹
  let Z := cgRobustMaxScore (ι:=Fin n) T hne g
  let U := cgRobustMaxScore (ι:=Fin n) T hne (fun t x => (g t x)^2)
  let L := (H/R^2)*(Real.exp 1-1)
  have ep : 0 ≤ Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have tp : 0 < t := by dsimp [t]; positivity
  have vp : 0 < v := by dsimp [v]; positivity
  have L0 : 0 ≤ L := by dsimp [L]; positivity
  have tv : 4*t^2 ≤ v := by
    apply le_of_eq
    dsimp [t,v]
    field_simp [Rp.ne']
    <;> ring
  have Zm := cg_robust_max_score_measurable (ι:=Fin n) T hne g Gm
  have Um := cg_robust_max_score_measurable (ι:=Fin n) T hne (fun t x => (g t x)^2)
    (fun t => (Gm t).pow_const _)
  have Zb z : |Z z| ≤ (n:ℝ)*R := by
    simpa only [Fintype.card_fin] using cg_robust_max_score_abs_bound (ι:=Fin n) T hne g R Gb z
  have Gb' t x : 0 ≤ (g t x)^2 ∧ (g t x)^2 ≤ R^2 := by
    refine ⟨sq_nonneg _,?_⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Gb t x) 2
  have Ub z : |U z| ≤ (n:ℝ)*R^2 := by
    simpa only [Fintype.card_fin] using cg_robust_max_score_abs_bound (ι:=Fin n) T hne
      (fun t x => (g t x)^2) (R^2)
      (fun t x => (abs_of_nonneg (Gb' t x).1).trans_le (Gb' t x).2) z
  have UL : (∫ z, Real.exp (v*U z) ∂Q) ≤ Real.exp L := by
    apply (cg_robust_max_score_mgf T hne (fun t x => (g t x)^2) P n (R^2)
      (sq_pos_of_pos Rp) (fun t => (Gm t).pow_const _) Gb').trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right UE (sq_nonneg _)) ep
  have B := cg_robust_weak_log_mgf P n Z U ((n:ℝ)*R) ((n:ℝ)*R^2) v ((n:ℝ)*V) L
    (by positivity) (by positivity) vp (by positivity) L0 Zm Um Zb Ub
    (cg_robust_replacement_square_bound T hne g P n R V Gm Gb GV) UL t tp tv
  have K : 4*((n:ℝ)*V + L/v) = A := by
    dsimp [L,v,A]
    field_simp [Rp.ne']
  rw [K] at B
  have I : Integrable (fun z => Real.exp (t*Z z)) Q := by
    refine cg_integrable_real_of_abs_bound _ _ (Real.exp (t*((n:ℝ)*R)))
      (measurable_const.mul Zm).exp (fun z => ?_)
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Zb z)) tp.le
  let b := E + A/(2*R) + 2*R*Real.log (1/q)
  have logBound : Real.log (mgf Z Q t) ≤ E*t+A*t^2 :=
    B.trans (add_le_add (mul_le_mul_of_nonneg_right ZE tp.le) (le_refl _))
  have expBound : mgf Z Q t ≤ Real.exp (E*t+A*t^2) := by
    have H := Real.exp_le_exp.mpr logBound
    rwa [Real.exp_log (mgf_pos I)] at H
  have extract : Real.exp (-t*b)*Real.exp (E*t+A*t^2) = q := by
    rw [← Real.exp_add]
    have K : -t*b + (E*t+A*t^2) = -Real.log (1/q) := by
      dsimp [b,t]
      field_simp [Rp.ne']
      <;> ring
    rw [K,Real.exp_neg,Real.exp_log (one_div_pos.mpr qp),one_div,inv_inv]
  change Q {z | b ≤ Z z} ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  exact (measure_ge_le_exp_mul_mgf (X:=Z) (μ:=Q) b tp.le I).trans
    ((mul_le_mul_of_nonneg_left expBound (Real.exp_pos _).le).trans_eq extract)

end CondGeoVerif.Supplement
end ReplayedModule38

-- CGFollowupRobustFractionalCS
section ReplayedModule39
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Weighted finite Cauchy-Schwarz, with genuine zero weights allowed. -/
theorem cg_robust_fractional_cs {ι : Type*} (I : Finset ι)
    (w a x : ι → ℝ) (w0 : ∀ i ∈ I, 0 ≤ w i)
    (az : ∀ i ∈ I, w i = 0 → a i = 0) :
    ∑ i ∈ I, a i*x i ≤
      Real.sqrt (∑ i ∈ I, (a i)^2/(w i)) * Real.sqrt (∑ i ∈ I, w i*(x i)^2) := by
  let f := fun i => a i/Real.sqrt (w i)
  let g := fun i => Real.sqrt (w i)*x i
  have P (i) (hi : i ∈ I) : f i*g i = a i*x i := by
    by_cases h : w i = 0
    · simp [f,g,h,az i hi h]
    · have hp : 0 < w i := lt_of_le_of_ne (w0 i hi) (Ne.symm h)
      dsimp [f,g]
      field_simp [Real.sqrt_ne_zero'.mpr hp]
  have F (i) (hi : i ∈ I) : (f i)^2 = (a i)^2 / w i := by
    dsimp [f]; rw [div_pow,Real.sq_sqrt (w0 i hi)]
  have G (i) (hi : i ∈ I) : (g i)^2 = w i*(x i)^2 := by
    dsimp [g]; rw [mul_pow,Real.sq_sqrt (w0 i hi)]
  rw [← sum_congr rfl P,← sum_congr rfl F,← sum_congr rfl G]
  exact Real.sum_mul_le_sqrt_mul_sqrt I f g

open Classical in
/-- Per-entry quadratic weight change in rounding to a 0/1 subset. The one
additional unit is only charged when a heavy index is excluded. -/
theorem cg_robust_round_charge (w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) (chosen : Prop)
    (H : chosen → (1/2:ℝ) ≤ w) :
    ((if chosen then 1 else 0) - w)^2 / w ≤
      (1-w) + if ¬chosen ∧ (1/2:ℝ) ≤ w then 1 else 0 := by
  classical
  by_cases h : chosen
  · have D := H h
    have wp : 0 < w := by linarith
    rw [if_pos h, if_neg (fun H => H.1 h), add_zero, div_le_iff₀ wp]
    nlinarith [mul_nonneg (show 0≤2*w-1 by linarith) (sub_nonneg.mpr w1)]
  · rw [if_neg h,zero_sub,neg_sq]
    by_cases z : w = 0
    · norm_num [z]
    · rw [pow_two,mul_div_cancel_right₀ _ z]
      by_cases W : (1/2:ℝ) ≤ w
      · rw [if_pos ⟨h,W⟩]; linarith
      · rw [if_neg (fun H => W H.2)]; linarith [lt_of_not_ge W]

end CondGeoVerif.Supplement
end ReplayedModule39

-- CGFollowupRobustMomentOp
section ReplayedModule40
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_outer_inner {d : ℕ} (a u v : Vec d) :
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (outer a) v) =
      inner ℝ u a * inner ℝ v a := by
  rw [Matrix.inner_toEuclideanCLM,outer,Matrix.vecMulVec_mulVec,dotProduct_smul]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,op_smul_eq_smul,smul_eq_mul]
  rw [dotProduct_comm u a]
  ring

theorem cg_robust_moment_op_le {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (T : Finset ι) (μ : Vec d) (B : ℝ) (B0 : 0 ≤ B)
    (bound : ∀ u : Vec d, ‖u‖ = 1 →
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, (inner ℝ u (z i - μ))^2 ≤ B) :
    HighDimProb.QuadraticForms.opNorm (momentOn z T μ) ≤ B := by
  classical
  unfold HighDimProb.QuadraticForms.opNorm
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le B0
  intro u v hu hv
  change inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z T μ) u) v ≤ B
  rw [real_inner_comm]
  unfold momentOn
  simp only [map_smul,map_sum,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    real_inner_smul_right,inner_sum,cg_robust_outer_inner]
  let b := (T.card : ℝ)⁻¹
  have b0 : 0 ≤ b := by dsimp [b]; positivity
  let su := ∑ x ∈ T, (inner ℝ u (z x - μ))^2
  let sv := ∑ x ∈ T, (inner ℝ v (z x - μ))^2
  have su0 : 0 ≤ su := by dsimp [su]; positivity
  have sv0 : 0 ≤ sv := by dsimp [sv]; positivity
  have U : b * su ≤ B := bound u hu
  have V : b * sv ≤ B := bound v hv
  calc
    _ ≤ b * (Real.sqrt sv * Real.sqrt su) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt T _ _) b0
    _ = Real.sqrt (b * sv) * Real.sqrt (b * su) := by
      rw [Real.sqrt_mul b0,Real.sqrt_mul b0]
      calc
        _ = (Real.sqrt b)^2 * (Real.sqrt sv * Real.sqrt su) := by rw [Real.sq_sqrt b0]
        _ = _ := by ring
    _ ≤ Real.sqrt B * Real.sqrt B := by
      exact mul_le_mul (Real.sqrt_le_sqrt V) (Real.sqrt_le_sqrt U) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B := Real.mul_self_sqrt B0

theorem cg_robust_norm_le_unit_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (B : ℝ) (B0 : 0 ≤ B) (h : ∀ u : E, ‖u‖ = 1 → inner ℝ u x ≤ B) :
    ‖x‖ ≤ B := by
  by_cases z : x = 0
  · simpa [z] using B0
  have xp : 0 < ‖x‖ := norm_pos_iff.mpr z
  let u := ‖x‖⁻¹ • x
  have uu : ‖u‖ = 1 := by simp [u,norm_smul,inv_mul_cancel₀ xp.ne']
  have v := h u uu
  dsimp [u] at v
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq] at v
  rwa [show ‖x‖⁻¹ * ‖x‖^2 = ‖x‖ by field_simp] at v

theorem cg_robust_meanOn_abs_test {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (T : Finset ι) (ht : T.Nonempty) (μ : Vec d) (B : ℝ) (B0 : 0 ≤ B)
    (bound : ∀ u : Vec d, ‖u‖ = 1 →
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, |inner ℝ u (z i - μ)| ≤ B) :
    ‖meanOn z T - μ‖ ≤ B := by
  apply cg_robust_norm_le_unit_test _ B B0
  intro u hu
  have C : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ht)
  have D : ∑ i ∈ T, (z i - μ) = (∑ i ∈ T, z i) - (T.card : ℝ) • μ := by
    simp [Finset.sum_sub_distrib,Finset.sum_const,Nat.cast_smul_eq_nsmul]
  have E : meanOn z T - μ = (T.card : ℝ)⁻¹ • ∑ i ∈ T, (z i - μ) := by
    rw [D,smul_sub,smul_smul,inv_mul_cancel₀ C,one_smul]; rfl
  rw [E,real_inner_smul_right,inner_sum]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => le_abs_self _)) (by positivity)).trans (bound u hu)

theorem cg_robust_opNorm_sub_scalar_id {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (Lshift : ℝ) :
    HighDimProb.QuadraticForms.opNorm (A - Lshift • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
      HighDimProb.QuadraticForms.opNorm A + |Lshift| := by
  unfold HighDimProb.QuadraticForms.opNorm
  rw [map_sub,map_smul,map_one]
  refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Vec d))
    (abs_nonneg _)).trans_eq (mul_one _)

end CondGeoVerif.Supplement
end ReplayedModule40

-- CGFollowupRobustFractionalRounding
section ReplayedModule41
open Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

/-- A common hard subset follows from one weighted directional certificate.
It preserves controlled mean and covariance for every large further subset. -/
theorem cg_robust_fractional_rounding {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ι → E) (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1)
    (A B : ℝ) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (mean : ‖∑ i, w i • x i‖ ≤ A)
    (cov : ∀ u : E, ‖u‖ = 1 → ∑ i,w i*(inner ℝ u (x i))^2 ≤ B) :
    let loss : ℝ := (Finset.univ : Finset ι).sum (fun i => 1-w i)
    ∃ J : Finset ι, (Fintype.card ι : ℝ)-2*loss ≤ J.card ∧
      ∀ T ⊆ J,
        ‖∑ i ∈ T, x i‖ ≤ A + Real.sqrt (loss+((J \ T).card : ℝ))*Real.sqrt B ∧
        ∀ u : E, ‖u‖ = 1 → ∑ i ∈ T, (inner ℝ u (x i))^2 ≤ 2*B := by
  classical
  let L : ℝ := ∑ i, (1 - w i)
  have L0 : 0 ≤ L := sum_nonneg (fun i _ => sub_nonneg.mpr (w1 i))
  let J := (Finset.univ : Finset ι).filter fun i => (1/2:ℝ) ≤ w i
  let D := Finset.univ \ J
  have DH : (D.card : ℝ)*(1/2) ≤ ∑ i ∈ D, (1 - w i) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hh := (mem_sdiff.mp hi).2
    have W : w i < 1/2 := lt_of_not_ge (fun z => hh (mem_filter.mpr ⟨mem_univ _,z⟩))
    linarith
  have DL : (D.card : ℝ)*(1/2) ≤ L := DH.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sub_nonneg.mpr (w1 i)))
  have split : (D.card : ℝ)+(J.card : ℝ) = Fintype.card ι := by
    exact_mod_cast (show D.card + J.card = Fintype.card ι by
      simpa only [D,Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J))
  refine ⟨J,by linarith,?_⟩
  intro T ts
  let a := fun i : ι => (if i ∈ T then (1:ℝ) else 0)-w i
  have ht i (hi : i ∈ T) : (1/2:ℝ) ≤ w i := (Finset.mem_filter.mp (ts hi)).2
  have az i (hi : i ∈ (Finset.univ : Finset ι)) (h : w i = 0) : a i = 0 := by
    have hT : i ∉ T := fun x => by linarith [ht i x]
    simp [a,hT,h]
  have F : ∑ i,(a i)^2/(w i) ≤ L+((J \ T).card : ℝ) := by
    calc
      _ ≤ ∑ i, ((1-w i) + if i ∈ J \ T then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        have E : (¬ i ∈ T ∧ (1/2:ℝ) ≤ w i) ↔ i ∈ J \ T := by
          simp [J, and_comm]
        by_cases Ht : i ∈ T <;> by_cases Hw : (1/2:ℝ) ≤ w i <;>
          simpa [a,Ht,Hw,J] using cg_robust_round_charge (w i) (w0 i) (w1 i) (i ∈ T) (ht i)
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have E : (Finset.univ : Finset ι).filter (fun i => i ∈ J \ T) = J \ T := by
          ext i; simp
        rw [E]
        simp [L]
  constructor
  · apply cg_robust_norm_le_unit_test _ _ (by positivity)
    intro u hu
    have m : ∑ i,w i*inner ℝ u (x i) ≤ A := by
      calc
        _ = inner ℝ u (∑ i,w i • x i) := by simp only [inner_sum,real_inner_smul_right]
        _ ≤ ‖u‖ * ‖∑ i,w i • x i‖ := real_inner_le_norm _ _
        _ ≤ A := by simpa only [hu,one_mul] using mean
    have cs := cg_robust_fractional_cs (Finset.univ : Finset ι) w a
      (fun i => inner ℝ u (x i)) (fun i _ => w0 i) az
    have tail : ∑ i,a i*inner ℝ u (x i) ≤
        Real.sqrt (L+((J \ T).card : ℝ))*Real.sqrt B := cs.trans
      (mul_le_mul (Real.sqrt_le_sqrt F) (Real.sqrt_le_sqrt (cov u hu))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have ID : inner ℝ u (∑ i ∈ T, x i) =
        (∑ i,a i*inner ℝ u (x i))+(∑ i,w i*inner ℝ u (x i)) := by
      simp only [inner_sum,← Finset.sum_add_distrib,a,sub_mul,sub_add_cancel,ite_mul,one_mul,zero_mul]
      rw [← Finset.sum_filter]
      congr
      ext i
      simp
    rw [ID]
    linarith
  · intro u hu
    calc
      _ ≤ ∑ i ∈ T, (2*w i)*(inner ℝ u (x i))^2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith [ht i hi]) (sq_nonneg _))
      _ = 2*∑ i ∈ T, w i*(inner ℝ u (x i))^2 := by simp only [Finset.mul_sum,mul_assoc]
      _ ≤ 2*∑ i, w i*(inner ℝ u (x i))^2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (w0 i) (sq_nonneg _))) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (cov u hu) (by norm_num)

end CondGeoVerif.Supplement
end ReplayedModule41

-- CGFollowupRobustTrimNorm
section ReplayedModule42
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Covariance control over a finite population gives a bound on the vector
sum over any subset, without any dependence on dimension. -/
theorem cg_robust_norm_sum_subset
    (x : ι → E) (S D : Finset ι) (hDS : D ⊆ S) (B : ℝ)
    (cov : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ S, (inner ℝ u (x i))^2 ≤ B) :
    ‖∑ i ∈ D, x i‖ ≤ Real.sqrt B * Real.sqrt (D.card : ℝ) := by
  let y : E := ∑ i ∈ D, x i
  change ‖y‖ ≤ _
  by_cases hz : y = 0
  · rw [hz,norm_zero]; positivity
  have yp : 0 < ‖y‖ := norm_pos_iff.mpr hz
  let u := ‖y‖⁻¹ • y
  have un : ‖u‖ = 1 := by
    simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg yp.le,inv_mul_cancel₀ yp.ne']
  have uy : inner ℝ u y = ‖y‖ := by
    rw [show u = ‖y‖⁻¹ • y by rfl,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have L : (∑ i ∈ D, (inner ℝ u (x i))^2) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg hDS (fun i _ _ => sq_nonneg _)).trans (cov u un)
  have C := Real.sum_mul_le_sqrt_mul_sqrt D (fun i => inner ℝ u (x i)) (fun _ => 1)
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at C
  have eq : ‖y‖ = ∑ i ∈ D, inner ℝ u (x i) := by rw [← uy]; exact inner_sum _ _ _
  rw [eq]
  exact C.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt L) (Real.sqrt_nonneg _))

/-- If the population is centered, removing a set of indices displaces the
mean of the retained set by at most the scaled bound on the removed sum. -/
theorem cg_robust_norm_trimmed_mean [DecidableEq ι]
    (x : ι → E) (S K : Finset ι) (hKS : K ⊆ S) (B : ℝ)
    (center : ∑ i ∈ S, x i = 0)
    (cov : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ S, (inner ℝ u (x i))^2 ≤ B) :
    ‖(K.card : ℝ)⁻¹ • ∑ i ∈ K, x i‖ ≤
      (K.card : ℝ)⁻¹ * (Real.sqrt B * Real.sqrt ((S \ K).card : ℝ)) := by
  have E : ∑ i ∈ K, x i = -(∑ i ∈ S \ K, x i) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_comm,center] using (Finset.sum_sdiff hKS : (∑ i ∈ S \ K, x i) + ∑ i ∈ K, x i = ∑ i ∈ S,x i)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),E,norm_neg]
  exact mul_le_mul_of_nonneg_left (cg_robust_norm_sum_subset x S (S \ K) Finset.sdiff_subset B cov) (by positivity)

end CondGeoVerif.Supplement
end ReplayedModule42

-- CGFollowupRobustOverlap
section ReplayedModule43
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement
variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def cgRobustSubsetMean (x : ι → E) (S : Finset ι) : E :=
    (S.card : ℝ)⁻¹ • ∑ i ∈ S, x i

theorem cg_robust_center_subset_mean (x : ι → E) (S : Finset ι) :
    ∑ i ∈ S, (x i - cgRobustSubsetMean x S) = 0 := by
  by_cases h : S = ∅
  · simp [h]
  have C : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,cgRobustSubsetMean]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ C,one_smul,sub_self]

theorem cg_robust_subset_mean_sub_const (x : ι → E) (T : Finset ι) (h : T.Nonempty)
    (a : E) :
    cgRobustSubsetMean (fun i => x i - a) T = cgRobustSubsetMean x T - a := by
  have C : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr h)
  simp only [cgRobustSubsetMean,Finset.sum_sub_distrib,Finset.sum_const,smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ C,one_smul]

theorem cg_robust_restrict_mean (x : ι → E) (S T : Finset ι) (hTS : T ⊆ S)
    (hT : T.Nonempty) (B : ℝ)
    (cov : ∀ u : E, ‖u‖ = 1 →
      ∑ i ∈ S, (inner ℝ u (x i - cgRobustSubsetMean x S))^2 ≤ B) :
    ‖cgRobustSubsetMean x T - cgRobustSubsetMean x S‖ ≤
      (T.card : ℝ)⁻¹ * (Real.sqrt B * Real.sqrt ((S \ T).card : ℝ)) := by
  rw [← cg_robust_subset_mean_sub_const x T hT]
  exact cg_robust_norm_trimmed_mean _ S T hTS B (cg_robust_center_subset_mean x S) cov

/-- Two partially observed populations that agree on their nonempty overlap
cannot have far-apart means if both have bounded directional variance. -/
theorem cg_robust_mean_of_agreeing_overlap (x y : ι → E)
    (S U T : Finset ι) (hTS : T ⊆ S) (hTU : T ⊆ U) (hT : T.Nonempty)
    (B C : ℝ) (agree : ∀ i ∈ T, x i = y i)
    (cx : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ S, (inner ℝ u (x i - cgRobustSubsetMean x S))^2 ≤ B)
    (cy : ∀ u : E, ‖u‖ = 1 → ∑ i ∈ U, (inner ℝ u (y i - cgRobustSubsetMean y U))^2 ≤ C) :
    ‖cgRobustSubsetMean x S - cgRobustSubsetMean y U‖ ≤
      (T.card : ℝ)⁻¹ * (Real.sqrt B * Real.sqrt ((S \ T).card : ℝ) +
        Real.sqrt C * Real.sqrt ((U \ T).card : ℝ)) := by
  have O : cgRobustSubsetMean x T = cgRobustSubsetMean y T := by
    unfold cgRobustSubsetMean
    rw [Finset.sum_congr rfl agree]
  have X := cg_robust_restrict_mean x S T hTS hT B cx
  have Y := cg_robust_restrict_mean y U T hTU hT C cy
  rw [O] at X
  rw [norm_sub_rev] at X
  calc
    _ ≤ ‖cgRobustSubsetMean x S - cgRobustSubsetMean y T‖ +
      ‖cgRobustSubsetMean y T - cgRobustSubsetMean y U‖ := by simpa only [dist_eq_norm] using dist_triangle (cgRobustSubsetMean x S) (cgRobustSubsetMean y T) (cgRobustSubsetMean y U)
    _ ≤ _ := (add_le_add X Y).trans_eq (by ring)
end CondGeoVerif.Supplement
end ReplayedModule43

-- CGFollowupRobustPooledWeightedStable
section ReplayedModule44
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

/-- Turn capped weighted mean and variance bounds into a single retained
subset stable against all subsequent removals up to the stated fraction. -/
theorem cg_robust_pooled_stable_from_weights {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} (x : ι → Vec d) (μ : Vec d) (w : ι → ℝ)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1) (e A B : ℝ)
    (ep : 0 < e) (es : e < 1 / 2) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (loss : ∑ i, (1 - w i) ≤ e*(Fintype.card ι : ℝ)/2)
    (mean : ‖∑ i, w i • (x i - μ)‖ ≤ (Fintype.card ι : ℝ)*A)
    (cov : ∀ u : Vec d, ‖u‖ = 1 →
      ∑ i,w i*(inner ℝ u (x i - μ))^2 ≤ (Fintype.card ι : ℝ)*B) :
    let Δ := 4*(A+Real.sqrt (2*e)*Real.sqrt B)+Real.sqrt (e*(8*B+1))
    ∃ J : Finset ι, (1-e)*(Fintype.card ι : ℝ) ≤ J.card ∧ IsStable x J e Δ μ 1 := by
  classical
  let M := (Fintype.card ι : ℝ)
  let L := ∑ i, (1 - w i)
  have Mp : 0 < M := by dsimp [M]; exact_mod_cast (Fintype.card_pos (α:=ι))
  let Δ := 4*(A+Real.sqrt (2*e)*Real.sqrt B)+Real.sqrt (e*(8*B+1))
  have Δ0 : 0 ≤ Δ := by dsimp [Δ]; positivity
  obtain ⟨J,cJ,HM⟩ := cg_robust_fractional_rounding (fun i => x i-μ) w w0 w1 (M*A) (M*B)
    (by positivity) (by positivity) mean cov
  have large : (1-e)*M ≤ J.card := by linarith
  refine ⟨J,large,?_⟩
  intro T hTJ ht hsize
  have Tp : 0 < (T.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ht)
  have J0 : 0 ≤ (J.card : ℝ) := by positivity
  have Tlarge : M ≤ 4*(T.card : ℝ) := by
    have HJ : M ≤ 2*J.card := by nlinarith [mul_nonneg (show 0≤1-2*e by linarith) Mp.le]
    have HT : (J.card:ℝ) ≤ 2*T.card := by nlinarith [mul_nonneg (show 0≤1-2*e by linarith) J0]
    linarith
  have hJ : (J.card : ℝ) ≤ M := by dsimp [M]; exact_mod_cast Finset.card_le_univ J
  have split : ((J \ T).card : ℝ) + T.card = J.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hTJ
  have cut : ((J \ T).card : ℝ) ≤ e*M := by
    have K := mul_le_mul_of_nonneg_left hJ ep.le
    linarith
  have Lcut : L+((J \ T).card : ℝ) ≤ (2*e)*M := by
    linarith [mul_nonneg ep.le Mp.le]
  have F : (T.card : ℝ)⁻¹*M ≤ 4 := by
    rw [inv_mul_eq_div,div_le_iff₀ Tp]
    exact Tlarge
  obtain ⟨boundM,boundC⟩ := HM T hTJ
  have hb : ‖∑ i ∈ T, (x i-μ)‖ ≤ M*(A+Real.sqrt (2*e)*Real.sqrt B) := by
    apply boundM.trans
    have H := Real.sqrt_le_sqrt Lcut
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*e)] at H
    rw [Real.sqrt_mul Mp.le]
    calc
      _ ≤ M*A + (Real.sqrt (2*e)*Real.sqrt M)*(Real.sqrt M*Real.sqrt B) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right H (by positivity))
      _ = _ := by
        calc
          _ = M*A + (Real.sqrt M)^2*(Real.sqrt (2*e)*Real.sqrt B) := by ring
          _ = _ := by rw [Real.sq_sqrt Mp.le]; ring
  constructor
  · have K : meanOn x T - μ = (T.card : ℝ)⁻¹ • ∑ i ∈ T, (x i-μ) := by
      exact (cg_robust_subset_mean_sub_const x T ht μ).symm
    rw [K,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (T.card : ℝ)⁻¹*(M*(A+Real.sqrt (2*e)*Real.sqrt B)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ 4*(A+Real.sqrt (2*e)*Real.sqrt B) := by rw [← mul_assoc]; gcongr
      _ ≤ Δ := by dsimp [Δ]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  · have op : HighDimProb.QuadraticForms.opNorm (momentOn x T μ) ≤ 8*B := by
      refine cg_robust_moment_op_le x T μ (8*B) (by positivity) ?_
      intro u hu
      calc
        _ ≤ (T.card : ℝ)⁻¹*(2*(M*B)) := mul_le_mul_of_nonneg_left (boundC u hu) (by positivity)
        _ = ((T.card : ℝ)⁻¹*M)*(2*B) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right F (by positivity)).trans_eq (by ring)
    have W : HighDimProb.QuadraticForms.opNorm (momentOn x T μ-1) ≤ 8*B+1 := by
      simpa using (cg_robust_opNorm_sub_scalar_id (momentOn x T μ) 1).trans (add_le_add op (le_refl |(1:ℝ)|))
    apply W.trans
    rw [le_div_iff₀ ep]
    have u : Real.sqrt (e*(8*B+1)) ≤ Δ := by
      dsimp [Δ]
      exact le_add_of_nonneg_left (by positivity)
    have v := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
    rw [Real.sq_sqrt (by positivity)] at v
    change (8*B+1)*e ≤ Δ^2
    simpa only [mul_comm (8*B+1) e] using v

end CondGeoVerif.Supplement
end ReplayedModule44

-- CGFollowupRobustPaleyCut
section ReplayedModule45
open MeasureTheory Set
namespace CondGeoVerif.Supplement

/-- A lower mass bound from the first and second moments of a nonnegative
variable, normalized to second moment one. -/
theorem cg_robust_paley_cut {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (W : X → ℝ) (Wm : Measurable W) (W0 : ∀ x, 0 ≤ W x)
    (WI : Integrable W P) (WS : Integrable (fun x => (W x)^2) P)
    (c : ℝ) (cp : 0 < c) (E : (∫ x,W x ∂P) = c) (S : (∫ x,(W x)^2 ∂P) = 1) :
    c^2/4 ≤ P.real {x | c/2 ≤ W x} := by
  let A := {x | c/2 ≤ W x}
  have Am : MeasurableSet A := measurableSet_le measurable_const Wm
  let f (x : X) := c/2+(c/4)*(W x)^2
  let g : X → ℝ := A.indicator (fun _ => 1/c)
  have fI : Integrable f P := (integrable_const (c/2)).add (WS.const_mul _)
  have gI : Integrable g P := (integrable_const _).indicator Am
  have H (x : X) : W x ≤ f x+g x := by
    by_cases h : x ∈ A
    · have C : W x ≤ (c/4)*(W x)^2 + 1/c := by
        apply le_of_mul_le_mul_left _ cp
        have J : c*((c/4)*(W x)^2 + 1/c) = (c*W x)^2/4+1 := by field_simp [cp.ne'] <;> ring
        rw [J]
        nlinarith [sq_nonneg (c*W x-2)]
      dsimp [f,g]
      rw [Set.indicator_of_mem h]
      linarith
    · have L : W x < c/2 := lt_of_not_ge h
      dsimp [f,g]
      rw [Set.indicator_of_notMem h,add_zero]
      linarith [mul_nonneg (show 0≤c/4 by positivity) (sq_nonneg (W x))]
  have K := integral_mono WI (fI.add gI) H
  change _ ≤ ∫ x,f x+g x ∂P at K
  rw [E,integral_add fI gI] at K
  have F : (∫ x,f x ∂P) = c/2+c/4 := by
    dsimp [f]
    rw [integral_add (integrable_const (c/2)) (WS.const_mul (c/4)),integral_const_mul,S]
    simp [Measure.real]
  have G : (∫ x,g x ∂P) = P.real A * (1/c) := by
    unfold g
    rw [integral_indicator_const _ Am,smul_eq_mul]
  rw [F,G] at K
  have B : c/4 ≤ P.real A / c := by
    calc
      _ ≤ P.real A * (1/c) := by linarith
      _ = _ := by ring
  have B' := (le_div_iff₀ cp).mp B
  exact (by ring : c^2/4=(c/4)*c).trans_le B'

/-- The good clipping domain retains at least half the lower-tail mass if
the positive radius is sufficiently large relative to the first moment. -/
theorem cg_robust_inter_mask_mass {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (W U : X → ℝ) (Wm : Measurable W) (Um : Measurable U)
    (U0 : ∀ x, 0 ≤ U x) (UI : Integrable U P) (UE : (∫ x,U x ∂P) ≤ 1)
    (c : ℝ) (cp : 0 < c) (low : c^2/4 ≤ P.real {x | c/2 ≤ W x}) :
    c^2/8 ≤ P.real {x | c/2 ≤ W x ∧ U x ≤ 8/c^2} := by
  let C := 8/c^2
  have Cp : 0 < C := by dsimp [C]; positivity
  let A := {x | c/2 ≤ W x}
  let B := {x | U x ≤ C}
  let T := {x | C ≤ U x}
  have TA : C * P.real T ≤ ∫ x,U x ∂P :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall U0) UI C
  have Tcap : P.real T ≤ c^2/8 := by
    have H := TA.trans UE
    rw [mul_comm] at H
    have N := (le_div_iff₀ Cp).2 H
    simpa [C,div_div_eq_mul_div,one_mul,one_div] using N
  have asub : A ⊆ (A ∩ B) ∪ T := by
    intro x h
    by_cases c : U x ≤ C
    · exact Or.inl ⟨h,c⟩
    · exact Or.inr (le_of_lt (lt_of_not_ge c))
  have J₀ : P.real A ≤ P.real ((A ∩ B) ∪ T) := measureReal_mono asub
  have J := J₀.trans (measureReal_union_le (A ∩ B) T)
  change c^2/8 ≤ P.real (A ∩ B)
  change c^2/4 ≤ P.real A at low
  linarith

end CondGeoVerif.Supplement
end ReplayedModule45

-- CGFollowupRobustTrim
section ReplayedModule46
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Dimension-free trimming from a single nonnegative weight certificate.
The same retained set works simultaneously for every direction. -/
theorem cg_robust_trim_weight_certificate {ι U : Type*} [Fintype ι]
    (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) (f : U → ι → ℝ)
    (f0 : ∀ u i, 0 ≤ f u i) (vanish : ∀ u i, w i = 0 → f u i = 0)
    (M : ℝ) (Mpos : 0 < M) (Mdef : (Fintype.card ι : ℝ) = M)
    (γ : ℝ) (γ0 : 0 < γ) (γ1 : γ < 1 / 2)
    (S : ℝ) (S0 : 0 ≤ S) (total : ∑ i, w i ≤ S)
    (dual : ∀ u, ∑ i, f u i / w i ≤ S) :
    ∃ I : Finset ι, (1-γ)*M ≤ I.card ∧
      ∀ u, (I.card : ℝ)⁻¹ * ∑ i ∈ I, f u i ≤ 2 * (S / M)^2 / γ := by
  classical
  by_cases Sz : S = 0
  · have Z (i : ι) : w i = 0 := by
      have P := Finset.single_le_sum (f:=w) (fun j (_ : j ∈ Finset.univ) => w0 j)
        (Finset.mem_univ i)
      linarith [w0 i]
    refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ,Mdef]; nlinarith
    · intro u; simp [Sz,vanish u _ (Z _)]
  have Sp : 0 < S := lt_of_le_of_ne S0 (Ne.symm Sz)
  let t := S / (γ*M)
  have tp : 0 < t := by dsimp [t]; positivity
  let I := Finset.univ.filter (fun i => w i ≤ t)
  let B := Finset.univ \ I
  have Bweight : (B.card : ℝ)*t ≤ ∑ i ∈ B, w i := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have H := (Finset.mem_sdiff.mp hi).2
    exact (lt_of_not_ge (fun h => H (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).le
  have Bcap : (B.card : ℝ) ≤ γ*M := by
    have K := Bweight.trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ B) (fun i _ _ => w0 i)).trans total)
    dsimp [t] at K
    have pos : 0 < γ*M := mul_pos γ0 Mpos
    rw [← mul_div_assoc, div_le_iff₀ pos] at K
    exact le_of_mul_le_mul_right (by simpa only [mul_comm S] using K) Sp
  have sub : I ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
  have split : (B.card : ℝ)+(I.card : ℝ)=M := by
    have C := Finset.card_sdiff_add_card_eq_card sub
    rw [Finset.card_univ] at C
    rw [← Mdef]
    exact_mod_cast C
  have size : (1-γ)*M ≤ I.card := by nlinarith
  have half : M/2 ≤ (I.card : ℝ) := by nlinarith
  refine ⟨I,size,fun u => ?_⟩
  have P : ∑ i ∈ I, f u i ≤ t*S := by
    calc
      _ ≤ ∑ i ∈ I, t*(f u i/w i) := by
        apply Finset.sum_le_sum
        intro i hi
        have small := (Finset.mem_filter.mp hi).2
        by_cases Z : w i=0
        · simp [vanish u i Z]
        have W : 0 < w i := lt_of_le_of_ne (w0 i) (Ne.symm Z)
        rw [← mul_div_assoc, le_div_iff₀ W]
        exact mul_le_mul_of_nonneg_right small (f0 u i) |> fun e => by simpa [mul_comm] using e
      _ = t*(∑ i ∈ I, f u i/w i) := (Finset.mul_sum ..).symm
      _ ≤ t*S := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => div_nonneg (f0 u i) (w0 i))).trans
          (dual u)) tp.le
  have Ipos : 0 < (I.card : ℝ) := by linarith
  rw [inv_mul_eq_div, div_le_iff₀ Ipos]
  apply P.trans
  calc
    t*S = (2 * (S/M)^2 / γ)*(M/2) := by
      dsimp [t]; field_simp [Mpos.ne',γ0.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left half (by positivity)

end CondGeoVerif.Supplement
end ReplayedModule46

-- CGFollowupRobustSquareRoot
section ReplayedModule47
open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

noncomputable def cgRobustMix {ι : Type*} (a b : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (1-t)*a i+t*b i

theorem cg_robust_mix_lower {ι : Type*} (a b : ι → ℝ) (a0 : ∀ i, 0 ≤ a i)
    (b0 : ∀ i, 0 ≤ b i) (t : ℝ) (ht : t ∈ Set.Icc 0 1) (i : ι) :
    (1-t)*Real.sqrt (a i) ≤ Real.sqrt (cgRobustMix a b t i) := by
  have P : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    _ ≤ Real.sqrt (1-t)*Real.sqrt (a i) := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have V := Real.sq_sqrt P
      have W : (1-t)^2 ≤ 1-t := by nlinarith [mul_nonneg ht.1 P]
      nlinarith [Real.sqrt_nonneg (1-t), sq_nonneg (Real.sqrt (1-t)-(1-t))]
    _ = Real.sqrt ((1-t)*a i) := (Real.sqrt_mul P _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by unfold cgRobustMix; nlinarith [mul_nonneg ht.1 (b0 i)])

theorem cg_robust_max_sqrt_support {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (H : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i,Real.sqrt (cgRobustMix a b t i)) ≤ ∑ i,Real.sqrt (a i)) :
    ∀ i, a i = 0 → b i = 0 := by
  classical
  intro i hi
  by_contra hb
  have bp : 0 < b i := lt_of_le_of_ne (b0 i) (Ne.symm hb)
  let S := ∑ j, Real.sqrt (a j)
  have S0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  let t := min (1/2:ℝ) (b i/(2*(S^2+1)))
  have tp : 0 < t := by unfold t; positivity
  have t1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have T : t ∈ Set.Icc (0:ℝ) 1 := ⟨tp.le,t1⟩
  have SMALL : t*S^2 < b i := by
    have B : t ≤ b i/(2*(S^2+1)) := min_le_right _ _
    have P := (le_div_iff₀ (by positivity : 0 < 2*(S^2+1))).mp B
    nlinarith [mul_nonneg tp.le (sq_nonneg S)]
  let A := (Finset.univ : Finset ι).erase i
  have S' : (∑ j ∈ A, Real.sqrt (a j))=S := by
    have E := Finset.sum_erase_add (Finset.univ : Finset ι)
      (fun j => Real.sqrt (a j)) (Finset.mem_univ i)
    simpa [hi,A,S] using E
  have G : Real.sqrt (t*b i) + (1-t)*S ≤ S := by
    calc
      _ = Real.sqrt (cgRobustMix a b t i) + ∑ j ∈ A, (1-t)*Real.sqrt (a j) := by
        rw [← Finset.mul_sum,S']
        simp [cgRobustMix,hi]
      _ ≤ Real.sqrt (cgRobustMix a b t i) + ∑ j ∈ A, Real.sqrt (cgRobustMix a b t j) :=
        add_le_add le_rfl (Finset.sum_le_sum (fun j _ => cg_robust_mix_lower a b a0 b0 t T j))
      _ = ∑ j,Real.sqrt (cgRobustMix a b t j) := by
        rw [add_comm]
        exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
      _ ≤ _ := H t T
  have R : Real.sqrt (t*b i) ≤ t*S := by linarith
  have sq := Real.sq_sqrt (mul_nonneg tp.le (b0 i))
  have X : (Real.sqrt (t*b i))^2 ≤ (t*S)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr R)
      (add_nonneg (mul_nonneg tp.le S0) (Real.sqrt_nonneg (t*b i)))]
  have Contra := mul_lt_mul_of_pos_left SMALL tp
  nlinarith

end CondGeoVerif.Supplement
end ReplayedModule47

-- CGFollowupRobustTangent
section ReplayedModule48
open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1300000 in
/-- At the maximizer of the sum of square roots along a convex segment, a
single vector of square-root weights controls every feasible direction. -/
theorem cg_robust_max_sqrt_tangent {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (H : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i,Real.sqrt (cgRobustMix a b t i)) ≤ ∑ i,Real.sqrt (a i)) :
    (∑ i, b i / Real.sqrt (a i)) ≤ ∑ i,Real.sqrt (a i) := by
  classical
  have off := cg_robust_max_sqrt_support a b a0 b0 H
  let g (i : ι) (t : ℝ) :=
    if a i = 0 then 0 else
      (b i-a i)/(Real.sqrt (cgRobustMix a b t i)+Real.sqrt (a i))
  have gcont (i : ι) : ContinuousAt (g i) 0 := by
    by_cases Z : a i=0
    · simp only [g,if_pos Z]
      exact continuousAt_const
    · have h : Continuous (fun t => cgRobustMix a b t i) := by
        unfold cgRobustMix
        fun_prop
      rw [show g i = (fun t => (b i-a i)/(Real.sqrt (cgRobustMix a b t i)+Real.sqrt (a i))) by
        funext t; simp [g,Z]]
      apply ContinuousAt.div continuousAt_const (h.continuousAt.sqrt.add continuousAt_const)
      exact (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (a0 i) (Ne.symm Z)))).ne'
  have cont : ContinuousAt (fun t => ∑ i,g i t) 0 := by
    have Hsum (s : Finset ι) : ContinuousAt (fun t => ∑ i ∈ s,g i t) 0 := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y:=(0:ℝ)))
      | insert i s hi ih => simpa only [Finset.sum_insert hi,Pi.add_def] using (gcont i).add ih
    exact Hsum Finset.univ
  have cut (t : ℝ) (T : t ∈ Set.Ioo (0:ℝ) 1) : (∑ i,g i t) ≤ 0 := by
    have e (i : ι) : t*(g i t) =
        Real.sqrt (cgRobustMix a b t i) - Real.sqrt (a i) := by
      by_cases Z : a i=0
      · simp [g,Z,off i Z,cgRobustMix]
      · have AA := Real.sqrt_pos.mpr (lt_of_le_of_ne (a0 i) (Ne.symm Z))
        have mix0 : 0 ≤ cgRobustMix a b t i := by
          unfold cgRobustMix
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr T.2.le) (a0 i)) (mul_nonneg T.1.le (b0 i))
        have DD : Real.sqrt (cgRobustMix a b t i)+Real.sqrt (a i) ≠ 0 :=
          (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) AA).ne'
        simp only [g,if_neg Z, ← mul_div_assoc]
        apply (div_eq_iff DD).mpr
        have A := Real.sq_sqrt (a0 i)
        have B := Real.sq_sqrt mix0
        unfold cgRobustMix at B ⊢
        nlinarith
    have B : t*(∑ i,g i t) ≤ 0 := by
      rw [Finset.mul_sum]
      simp_rw [e,Finset.sum_sub_distrib]
      exact sub_nonpos.mpr (H t ⟨T.1.le,T.2.le⟩)
    exact nonpos_of_mul_nonpos_right B T.1
  haveI : NeBot (𝓝[Set.Ioo (0:ℝ) 1] 0) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    norm_num
  have L : (∑ i,g i 0) ≤ 0 := le_of_tendsto
    cont.continuousWithinAt (eventually_mem_nhdsWithin.mono cut)
  have identity (i : ι) : 2*g i 0 = b i / Real.sqrt (a i) - Real.sqrt (a i) := by
    by_cases Z : a i=0
    · simp [g,Z,off i Z]
    have R : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (a0 i) (Ne.symm Z))
    simp only [g, if_neg Z, cgRobustMix, sub_zero, one_mul,zero_mul,add_zero]
    have Q := Real.sq_sqrt (a0 i)
    field_simp [R.ne',show Real.sqrt (a i)+Real.sqrt (a i) ≠ 0 by positivity]
    nlinarith
  have S := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2 by norm_num) L
  rw [Finset.mul_sum] at S
  simp_rw [identity,Finset.sum_sub_distrib] at S
  exact sub_nonpos.mp S

end CondGeoVerif.Supplement
end ReplayedModule48

-- CGFollowupRobustCompact
section ReplayedModule49
open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Turn a uniform square-root bound over mixtures into one common trimming
certificate. Works for infinite, compact families of directions. -/
theorem cg_robust_convex_trim {ι U : Type*} [Fintype ι] [TopologicalSpace U]
    (D : Set U) (DN : D.Nonempty) (DC : IsCompact D) (q : U → ι → ℝ)
    (qc : Continuous q) (q0 : ∀ u ∈ D, ∀ i, 0 ≤ q u i)
    (S : ℝ) (S0 : 0 ≤ S)
    (cap : ∀ a ∈ convexHull ℝ (q '' D), (∑ i,Real.sqrt (a i)) ≤ S)
    (M : ℝ) (Mp : 0 < M) (Md : (Fintype.card ι : ℝ) = M)
    (γ : ℝ) (γ0 : 0 < γ) (γ1 : γ < 1 / 2) :
    ∃ I : Finset ι, (1-γ)*M ≤ I.card ∧
      ∀ u ∈ D, (I.card : ℝ)⁻¹ * ∑ i ∈ I, q u i ≤ 2*(S/M)^2/γ := by
  classical
  let G := convexHull ℝ (q '' D)
  let K := closure G
  let A (a : ι → ℝ) := ∑ i,Real.sqrt (a i)
  have qcA : Continuous A := continuous_finsetSum _ (fun i _ => (continuous_apply i).sqrt)
  have Kcomp : IsCompact K := ((isBounded_convexHull).mpr
    (DC.image qc).isBounded).isCompact_closure
  have Knon : K.Nonempty := (DN.image q).mono
    ((subset_convexHull ℝ (q '' D)).trans subset_closure)
  have Kconv : Convex ℝ K := (convex_convexHull ℝ (q '' D)).closure
  have N : ∀ a ∈ K, ∀ i, 0 ≤ a i := by
    intro a ha i
    have H : G ⊆ {a | 0 ≤ a i} := by
      apply convexHull_min
      · rintro b ⟨u,hu,rfl⟩
        exact q0 u hu i
      · intro x hx y hy c d c0 d0 _
        exact add_nonneg (mul_nonneg c0 hx) (mul_nonneg d0 hy)
    exact (closure_minimal H (isClosed_le continuous_const (continuous_apply i))) ha
  have Qcap : ∀ a ∈ K, A a ≤ S := by
    intro a ha
    exact (closure_minimal cap (isClosed_le qcA continuous_const)) ha
  obtain ⟨a,ha,hm⟩ := Kcomp.exists_isMaxOn Knon qcA.continuousOn
  have segment (u : D) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∑ i,Real.sqrt (cgRobustMix a (q u) t i) ≤ ∑ i,Real.sqrt (a i) := by
    have Q : q u ∈ K := subset_closure (subset_convexHull ℝ _ ⟨u,u.property,rfl⟩)
    have R : (1-t) • a + t • q u ∈ K :=
      Kconv ha Q (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hm R
  let w i := Real.sqrt (a i)
  let f (u : D) i := q u i
  have vanish (u : D) (i : ι) (h : w i = 0) : f u i = 0 := by
    have h' : a i = 0 := by
      have Q := Real.sq_sqrt (N a ha i)
      change Real.sqrt (a i) = 0 at h
      rw [h] at Q
      simpa using Q.symm
    exact cg_robust_max_sqrt_support a (q u) (N a ha) (q0 u u.property) (segment u) i h'
  have dual (u : D) : (∑ i,f u i/w i) ≤ S :=
    (cg_robust_max_sqrt_tangent a (q u) (N a ha) (q0 u u.property) (segment u)).trans (Qcap a ha)
  obtain ⟨I,hi,upper⟩ := cg_robust_trim_weight_certificate w (fun i => Real.sqrt_nonneg _)
    f (fun u i => q0 u u.property i) vanish M Mp Md γ γ0 γ1 S S0 (Qcap a ha) dual
  exact ⟨I,hi,fun u hu => upper ⟨u,hu⟩⟩

end CondGeoVerif.Supplement
end ReplayedModule49

-- CGFollowupRobustGaussMoments
section ReplayedModule50
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustNormalAbs : ℝ := ∫ x : ℝ, |x| ∂gaussianReal 0 1

theorem cg_robust_normal_abs_pos : 0 < cgRobustNormalAbs := by
  let μ := gaussianReal 0 1
  have I : Integrable (fun x : ℝ => |x|) μ :=
    ((memLp_id_gaussianReal (μ:=0) (v:=1) 1).integrable (by simp)).abs
  have N : 0 ≤ cgRobustNormalAbs := integral_nonneg (fun _ => abs_nonneg _)
  apply lt_of_le_of_ne N
  intro H
  have E := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) I).mp H.symm
  have Z : (fun x : ℝ => x) =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [E] with x hx
    exact abs_eq_zero.mp hx
  have V := variance_congr Z
  change Var[fun x : ℝ => x; gaussianReal 0 1] = _ at V
  rw [variance_fun_id_gaussianReal, show (fun _ : ℝ => (0:ℝ)) = 0 from rfl, variance_zero] at V
  norm_num at V

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cg_robust_gauss_abs (L : StrongDual ℝ E) :
    (∫ x, |L x| ∂stdGaussian E) = cgRobustNormalAbs * ‖L‖ := by
  change (∫ x, (fun y : ℝ => |y|) (L x) ∂stdGaussian E) = _
  rw [← integral_map L.continuous.aemeasurable (by fun_prop),
    IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have E : (.mk (‖L‖^2) (sq_nonneg _) : ℝ≥0) = (‖L‖^2).toNNReal :=
    (Real.toNNReal_of_nonneg (sq_nonneg _)).symm
  have P := gaussianReal_map_const_mul (μ:=0) (v:=1) ‖L‖
  rw [mul_zero,mul_one,E] at P
  rw [← P, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (norm_nonneg L)]
  rw [integral_const_mul, mul_comm]
  rfl

theorem cg_robust_gauss_square_integrable (L : StrongDual ℝ E) :
    Integrable (fun x => (L x)^2) (stdGaussian E) := by
  have I := IsGaussian.memLp_dual (stdGaussian E) L 2 (by norm_num)
  simpa only [Real.norm_eq_abs, sq_abs] using I.integrable_norm_pow (p:=2) (by norm_num)

theorem cg_robust_gauss_square (L : StrongDual ℝ E) :
    (∫ x, (L x)^2 ∂stdGaussian E) = ‖L‖^2 := by
  have H := variance_eq_integral (μ:=stdGaussian E) L.continuous.aemeasurable
  simpa only [integral_strongDual_stdGaussian,sub_zero, variance_dual_stdGaussian] using H.symm

end CondGeoVerif.Supplement
end ReplayedModule50

-- CGFollowupRobustGaussClipped
section ReplayedModule51
open MeasureTheory ProbabilityTheory Set
namespace CondGeoVerif.Supplement

noncomputable def cgRobustProbeRadius : ℝ := 8/cgRobustNormalAbs^2
noncomputable def cgRobustProbeMass : ℝ := (cgRobustNormalAbs^2/8) * min 1 (cgRobustNormalAbs^2/4)

theorem cg_robust_probe_radius_pos : 0 < cgRobustProbeRadius := by
  unfold cgRobustProbeRadius
  exact div_pos (by norm_num) (sq_pos_of_pos cg_robust_normal_abs_pos)

theorem cg_robust_probe_mass_pos : 0 < cgRobustProbeMass := by
  unfold cgRobustProbeMass
  exact mul_pos (div_pos (sq_pos_of_pos cg_robust_normal_abs_pos) (by norm_num))
    (lt_min (by norm_num) (div_pos (sq_pos_of_pos cg_robust_normal_abs_pos) (by norm_num)))

/-- A clipped square of a Gaussian linear probe retains a universal portion
of min(R², variance) even when large-norm probes are discarded. -/
theorem cg_robust_gauss_clipped_lower {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℝ E) (U : E → ℝ) (Um : Measurable U) (U0 : ∀ x, 0 ≤ U x)
    (UI : Integrable U (stdGaussian E)) (UE : (∫ x,U x ∂stdGaussian E) ≤ 1) (R : ℝ) :
    let G := {x | U x ≤ cgRobustProbeRadius}
    let f := G.indicator (fun x => min (R^2) ((L x)^2))
    Integrable f (stdGaussian E) ∧
      cgRobustProbeMass * min (R^2) (‖L‖^2) ≤ ∫ x,f x ∂stdGaussian E := by
  intro G f
  let μ := stdGaussian E
  let c := cgRobustNormalAbs
  have cp : 0 < c := cg_robust_normal_abs_pos
  let k := min 1 (c^2/4)
  have k0 : 0 ≤ k := le_min (by norm_num) (by positivity)
  have k1 : k ≤ 1 := min_le_left _ _
  have kp : k ≤ c^2/4 := min_le_right _ _
  have GM : MeasurableSet G := measurableSet_le Um measurable_const
  have fm : Measurable f := by
    unfold f
    exact
    (measurable_const (a:=R^2) |>.min (L.continuous.measurable.pow_const 2)).indicator GM
  have f0 x : 0 ≤ f x := by
    exact Set.indicator_nonneg (fun _ _ => le_min (sq_nonneg _) (sq_nonneg _)) x
  have fI : Integrable f μ := by
    refine cg_integrable_real_of_abs_bound μ _ (R^2) fm (fun x => ?_)
    rw [abs_of_nonneg (f0 x)]
    by_cases h : x ∈ G
    · exact (Set.indicator_of_mem h _).le.trans (min_le_left _ _)
    · rw [show f x = 0 from Set.indicator_of_notMem h _]
      positivity
  refine ⟨fI,?_⟩
  by_cases L0 : ‖L‖ = 0
  · rw [L0,zero_pow (by decide : (2:ℕ)≠0),min_eq_right (sq_nonneg _),mul_zero]
    exact integral_nonneg f0
  have Lp : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm L0)
  let W x := |L x| / ‖L‖
  have Wm : Measurable W := L.continuous.measurable.abs.div_const _
  have W0 x : 0 ≤ W x := div_nonneg (abs_nonneg _) Lp.le
  have WI : Integrable W μ := ((IsGaussian.integrable_dual μ L).abs).div_const _
  have SQ x : (W x)^2 = (L x)^2 / ‖L‖^2 := by dsimp [W]; rw [div_pow,sq_abs]
  have WS : Integrable (fun x => (W x)^2) μ := by
    simp_rw [SQ]
    exact (cg_robust_gauss_square_integrable L).div_const _
  have absE : (∫ x,W x ∂μ) = c := by
    dsimp [W,μ]
    rw [integral_div,cg_robust_gauss_abs,mul_div_cancel_right₀ _ Lp.ne']
  have sqE : (∫ x,(W x)^2 ∂μ) = 1 := by
    simp_rw [SQ]
    rw [integral_div,show (∫ x,(L x)^2 ∂μ) = ‖L‖^2 from cg_robust_gauss_square L,
      div_self (pow_ne_zero _ Lp.ne')]
  have mA := cg_robust_paley_cut μ W Wm W0 WI WS c cp absE sqE
  have mm := cg_robust_inter_mask_mass μ W U Wm Um U0 UI UE c cp mA
  let A := {x | c/2 ≤ W x ∧ U x ≤ cgRobustProbeRadius}
  have Am : MeasurableSet A := (measurableSet_le measurable_const Wm).inter GM
  let a := k * min (R^2) (‖L‖^2)
  have a0 : 0 ≤ a := mul_nonneg k0 (le_min (sq_nonneg _) (sq_nonneg _))
  have sub x : A.indicator (fun _ => a) x ≤ f x := by
    by_cases hx : x ∈ A
    · have hW : c/2 ≤ W x := hx.1
      have hG : x ∈ G := hx.2
      rw [Set.indicator_of_mem hx,show f x = min (R^2) ((L x)^2) from Set.indicator_of_mem hG _]
      apply le_min
      · exact (mul_le_of_le_one_left (le_min (sq_nonneg _) (sq_nonneg _)) k1).trans (min_le_left _ _)
      · have P₁ : (c/2)*‖L‖ ≤ |L x| := (le_div_iff₀ Lp).mp hW
        have P₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (c/2)*‖L‖) P₁ 2
        rw [sq_abs] at P₂
        calc
          _ ≤ k*‖L‖^2 := mul_le_mul_of_nonneg_left (min_le_right _ _) k0
          _ ≤ (c^2/4)*‖L‖^2 := mul_le_mul_of_nonneg_right kp (sq_nonneg _)
          _ = ((c/2)*‖L‖)^2 := by ring
          _ ≤ _ := P₂
    · rw [Set.indicator_of_notMem hx]
      exact f0 x
  have I := integral_mono ((integrable_const a).indicator Am) fI sub
  rw [integral_indicator_const _ Am,smul_eq_mul] at I
  have mass : c^2/8 ≤ μ.real A := mm
  apply I.trans'
  have H := mul_le_mul_of_nonneg_right mass a0
  apply H.trans' _
  unfold cgRobustProbeMass a k c
  ring_nf
  exact le_rfl

end CondGeoVerif.Supplement
end ReplayedModule51

-- CGFollowupRobustProjection
section ReplayedModule52
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustLinear {J : Type*} [Fintype J] (a : J → ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ J) := innerSL ℝ (WithLp.toLp 2 a)

theorem cg_robust_linear_apply {J : Type*} [Fintype J] (a : J → ℝ)
    (x : EuclideanSpace ℝ J) : cgRobustLinear a x = ∑ j, a j*x j := by
  simp [cgRobustLinear,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem cg_robust_linear_sq {J : Type*} [Fintype J] (a : J → ℝ) :
    ‖cgRobustLinear a‖^2 = ∑ j, (a j)^2 := by
  rw [cgRobustLinear,innerSL_apply_norm,EuclideanSpace.real_norm_sq_eq]

noncomputable def cgRobustProbe {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (z : EuclideanSpace ℝ J) : EuclideanSpace ℝ K :=
  ∑ j, (Real.sqrt (w j) * z j) • u j

theorem cg_robust_probe_inner {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (z : EuclideanSpace ℝ J) (v : EuclideanSpace ℝ K) :
    ⟪cgRobustProbe w u z, v⟫ = cgRobustLinear (fun j => Real.sqrt (w j) * ⟪u j,v⟫) z := by
  rw [cgRobustProbe,cg_robust_linear_apply,sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left]
  ring

theorem cg_robust_probe_coord {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (z : EuclideanSpace ℝ J) (i : K) :
    cgRobustProbe w u z i = cgRobustLinear (fun j => Real.sqrt (w j) * u j i) z := by
  rw [cgRobustProbe,cg_robust_linear_apply]
  change (EuclideanSpace.proj i) (∑ j, (Real.sqrt (w j) * z j) • u j) = _
  rw [map_sum]
  simp only [map_smul,EuclideanSpace.coe_proj,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cg_robust_probe_expected_norm {J K : Type*} [Fintype J] [Fintype K]
    (w : J → ℝ) (u : J → EuclideanSpace ℝ K) (w0 : ∀ j, 0 ≤ w j)
    (ws : ∑ j,w j=1) (u1 : ∀ j, ‖u j‖ ≤ 1) :
    let μ := stdGaussian (EuclideanSpace ℝ J)
    Integrable (fun z => ‖cgRobustProbe w u z‖) μ ∧ (∫ z, ‖cgRobustProbe w u z‖ ∂μ) ≤ 1 := by
  classical
  intro μ
  let L (i : K) := cgRobustLinear (fun j => Real.sqrt (w j)*u j i)
  have coordinates (x : EuclideanSpace ℝ J) :
      ‖cgRobustProbe w u x‖^2 = ∑ i,L i x ^2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq,cg_robust_probe_coord,L]
  have sqint : Integrable (fun z => ‖cgRobustProbe w u z‖^2) μ := by
    simp_rw [coordinates]
    exact integrable_finsetSum _ (fun i _ => cg_robust_gauss_square_integrable (L i))
  have normint : Integrable (fun z => ‖cgRobustProbe w u z‖) μ := by
    refine ((integrable_const (1:ℝ)).add sqint).mono' (by unfold cgRobustProbe; fun_prop) ?_
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      change ‖cgRobustProbe w u z‖ ≤ 1 + ‖cgRobustProbe w u z‖^2
      nlinarith [sq_nonneg (‖cgRobustProbe w u z‖ - 1)])
  have sqbd : (∫ z, ‖cgRobustProbe w u z‖^2 ∂μ) ≤ 1 := by
    simp_rw [coordinates]
    rw [integral_finsetSum _ (fun i _ => cg_robust_gauss_square_integrable (L i))]
    change (∑ i,∫ z,L i z^2 ∂stdGaussian (EuclideanSpace ℝ J)) ≤ (1:ℝ)
    simp_rw [cg_robust_gauss_square,L,cg_robust_linear_sq,mul_pow,Real.sq_sqrt (w0 _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    rw [← ws]
    apply Finset.sum_le_sum
    intro j _
    have P : ‖u j‖^2 ≤ 1 := by nlinarith [norm_nonneg (u j),u1 j]
    simpa using mul_le_mul_of_nonneg_left P (w0 j)
  refine ⟨normint,?_⟩
  have P : (∫ z, ‖cgRobustProbe w u z‖ ∂μ) ≤
      ∫ z, (1+‖cgRobustProbe w u z‖^2)/2 ∂μ := by
    apply integral_mono normint (((integrable_const (1:ℝ)).add sqint).div_const 2)
    intro z
    change ‖cgRobustProbe w u z‖ ≤ (1+‖cgRobustProbe w u z‖^2)/2
    nlinarith [sq_nonneg (‖cgRobustProbe w u z‖-1)]
  rw [integral_div,integral_add (integrable_const _) sqint] at P
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at P
  linarith

end CondGeoVerif.Supplement
end ReplayedModule52

-- CGFollowupRobustMajorant
section ReplayedModule53
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustQuadratics {I K : Type*} [Fintype K]
    (v : I → EuclideanSpace ℝ K) (u : EuclideanSpace ℝ K) (i : I) := ⟪u,v i⟫^2

set_option maxHeartbeats 1500000 in
/-- Gaussian factorization for the square-root functional on mixtures of
directional squared projections. The bound is dimension independent. -/
theorem cg_robust_sqrt_majorant {I K : Type*} [Fintype I] [Fintype K]
    (v : I → EuclideanSpace ℝ K) (R : ℝ) (R0 : 0 ≤ R)
    (bound : ∀ x : EuclideanSpace ℝ K, (∑ i,|⟪x,v i⟫|) ≤ R*‖x‖)
    (a : I → ℝ)
    (M : a ∈ convexHull ℝ (cgRobustQuadratics v '' Metric.closedBall 0 1)) :
    (∑ i,Real.sqrt (a i)) ≤ R / cgRobustNormalAbs := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at M
  obtain ⟨J,_,w,z,w0,ws,H,eq⟩ := M
  choose u uB U using H
  have U1 (j : J) : ‖u j‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using uB j
  let μ := stdGaussian (EuclideanSpace ℝ J)
  let Y := cgRobustProbe w u
  let L (i : I) := cgRobustLinear (fun j => Real.sqrt (w j) * ⟪u j,v i⟫)
  have Aq (i : I) : a i = ∑ j,w j*⟪u j,v i⟫^2 := by
    have Q := congrFun eq i
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← U,cgRobustQuadratics] using Q.symm
  have Ln (i : I) : ‖L i‖ = Real.sqrt (a i) := by
    symm
    have a0 : 0 ≤ a i := by
      rw [Aq]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (w0 j) (sq_nonneg _))
    apply (Real.sqrt_eq_iff_eq_sq a0 (norm_nonneg (L i))).2
    rw [Aq]
    simp only [L,cg_robust_linear_sq]
    simp_rw [mul_pow,Real.sq_sqrt (w0 _)]
  have form (i : I) (x : EuclideanSpace ℝ J) : ⟪Y x,v i⟫ = L i x :=
    cg_robust_probe_inner w u x (v i)
  have Iabs (i : I) : Integrable (fun x => |⟪Y x,v i⟫|) μ := by
    simp_rw [form]
    exact (IsGaussian.integrable_dual μ (L i)).abs
  have I (i : I) : (∫ x, |⟪Y x,v i⟫| ∂μ) = cgRobustNormalAbs*Real.sqrt (a i) := by
    simp_rw [form]
    exact (cg_robust_gauss_abs (L i)).trans (congrArg (fun r => cgRobustNormalAbs*r) (Ln i))
  have F := cg_robust_probe_expected_norm w u w0 ws U1
  have E : (∫ x, ∑ i,|⟪Y x,v i⟫| ∂μ) ≤ ∫ x, R*‖Y x‖ ∂μ :=
    integral_mono (integrable_finsetSum _ (fun i _ => Iabs i))
      (F.1.const_mul R) (fun x => bound (Y x))
  rw [integral_finsetSum _ (fun i _ => Iabs i),integral_const_mul] at E
  simp_rw [I,← Finset.mul_sum] at E
  apply (le_div_iff₀ cg_robust_normal_abs_pos).mpr
  rw [mul_comm]
  exact E.trans ((mul_le_mul_of_nonneg_left F.2 R0).trans_eq (mul_one R))

end CondGeoVerif.Supplement
end ReplayedModule53

-- CGFollowupRobustSmoothCap
section ReplayedModule54
open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

noncomputable def cgRobustCap (R x : ℝ) : ℝ := R*x/(R+x)
noncomputable def cgRobustCapWeight (R x : ℝ) : ℝ := (R/(R+x))^2

theorem cg_robust_cap_le_min (R x : ℝ) (Rp : 0 < R) (x0 : 0 ≤ x) :
    cgRobustCap R x ≤ min R x := by
  apply le_min <;> unfold cgRobustCap <;> rw [div_le_iff₀ (by linarith : 0 < R+x)]
  · nlinarith [sq_nonneg R]
  · nlinarith [sq_nonneg x]

theorem cg_robust_cap_weight_bounds (R x : ℝ) (Rp : 0 < R) (x0 : 0 ≤ x) :
    0 ≤ cgRobustCapWeight R x ∧ cgRobustCapWeight R x ≤ 1 ∧
      cgRobustCapWeight R x * x ≤ cgRobustCap R x ∧
      1-cgRobustCapWeight R x ≤ 2*(cgRobustCap R x)/R := by
  let z := R/(R+x)
  have D : 0 < R+x := by linarith
  have z0 : 0 ≤ z := div_nonneg Rp.le D.le
  have z1 : z≤1 := (div_le_iff₀ D).mpr (by linarith)
  have w : cgRobustCapWeight R x = z^2 := rfl
  have f : cgRobustCap R x = z*x := by
    unfold cgRobustCap z
    ring
  have t : 1-z = cgRobustCap R x/R := by
    unfold cgRobustCap z
    field_simp [Rp.ne',D.ne']
    <;> ring
  rw [w]
  refine ⟨sq_nonneg _,by nlinarith [mul_nonneg z0 (sub_nonneg.mpr z1)],?_ ,?_⟩
  · rw [f]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg z0 (sub_nonneg.mpr z1)]) x0
  · rw [mul_div_assoc,← t]
    nlinarith [sq_nonneg (1-z)]

set_option maxHeartbeats 1500000 in
theorem cg_robust_max_cap_tangent {ι : Type*} [Fintype ι]
    (R : ℝ) (Rp : 0 < R) (a b : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (b0 : ∀ i, 0 ≤ b i)
    (H : ∀ t ∈ Set.Icc (0:ℝ) 1, (∑ i,cgRobustCap R (cgRobustMix a b t i)) ≤
      ∑ i,cgRobustCap R (a i)) :
    ∑ i,cgRobustCapWeight R (a i)*b i ≤ ∑ i,cgRobustCapWeight R (a i)*a i := by
  classical
  let g (i : ι) (t : ℝ) :=
    R^2*(b i-a i)/((R+cgRobustMix a b t i)*(R+a i))
  have gcont (i : ι) : ContinuousAt (g i) 0 := by
    have Hc : Continuous (fun t => cgRobustMix a b t i) := by
      unfold cgRobustMix; fun_prop
    apply ContinuousAt.div continuousAt_const ((continuousAt_const.add Hc.continuousAt).mul continuousAt_const)
    have D : 0 < R+a i := by linarith [a0 i]
    simpa [cgRobustMix] using (mul_ne_zero D.ne' D.ne')
  have cont : ContinuousAt (fun t => ∑ i,g i t) 0 := by
    have Hsum (s : Finset ι) : ContinuousAt (fun t => ∑ i ∈ s,g i t) 0 := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y:=(0:ℝ)))
      | insert i s hi ih => simpa only [Finset.sum_insert hi,Pi.add_def] using (gcont i).add ih
    exact Hsum Finset.univ
  have cut (t : ℝ) (T : t ∈ Set.Ioo (0:ℝ) 1) : (∑ i,g i t) ≤ 0 := by
    have iden (i : ι) : t*(g i t) =
        cgRobustCap R (cgRobustMix a b t i) - cgRobustCap R (a i) := by
      have Da : 0 < R+a i := by linarith [a0 i]
      have Db : 0 < R+cgRobustMix a b t i := by
        have E : 0 ≤ cgRobustMix a b t i :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr T.2.le) (a0 i)) (mul_nonneg T.1.le (b0 i))
        linarith
      unfold g cgRobustCap
      field_simp [Da.ne',Db.ne']
      unfold cgRobustMix
      ring
    have S : t*(∑ i,g i t) ≤ 0 := by
      rw [Finset.mul_sum]
      simp_rw [iden,Finset.sum_sub_distrib]
      exact sub_nonpos.mpr (H t ⟨T.1.le,T.2.le⟩)
    exact nonpos_of_mul_nonpos_right S T.1
  haveI : NeBot (𝓝[Set.Ioo (0:ℝ) 1] 0) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    norm_num
  have L : (∑ i,g i 0) ≤ 0 := le_of_tendsto
    cont.continuousWithinAt (eventually_mem_nhdsWithin.mono cut)
  have E (i : ι) : g i 0 =
      cgRobustCapWeight R (a i)*b i - cgRobustCapWeight R (a i)*a i := by
    simp only [g,cgRobustMix,sub_zero,one_mul,zero_mul,add_zero,cgRobustCapWeight]
    field_simp [show R+a i ≠ 0 by linarith [a0 i]]
    <;> ring
  simp_rw [E,Finset.sum_sub_distrib] at L
  exact sub_nonpos.mp L

end CondGeoVerif.Supplement
end ReplayedModule54

-- CGFollowupRobustCommonWeights
section ReplayedModule55
open Filter Set Finset
open scoped BigOperators Topology
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Uniform clipped moments over convex mixtures yield one common fractional
certificate. Smooth capping replaces a minimax argument by a tangent bound. -/
theorem cg_robust_common_weights {ι U : Type*} [Fintype ι] [TopologicalSpace U]
    (D : Set U) (DN : D.Nonempty) (DC : IsCompact D) (q : U → ι → ℝ)
    (qc : Continuous q) (q0 : ∀ u ∈ D, ∀ i, 0 ≤ q u i)
    (R : ℝ) (Rp : 0 < R) (S : ℝ)
    (cap : ∀ a ∈ convexHull ℝ (q '' D), (∑ i,min R (a i)) ≤ S) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, (1 - w i)) ≤ 2*S/R ∧ ∀ u ∈ D, ∑ i,w i*q u i ≤ S := by
  classical
  let G := convexHull ℝ (q '' D)
  let K := closure G
  let A (a : ι → ℝ) := ∑ i,cgRobustCap R (max (a i) 0)
  have cq : Continuous (fun x : ℝ => cgRobustCap R (max x 0)) := by
    unfold cgRobustCap
    fun_prop (disch := exact fun x => (add_pos_of_pos_of_nonneg Rp (le_max_right x 0)).ne')
  have cA : Continuous A := continuous_finsetSum _ (fun i _ => cq.comp (continuous_apply i))
  have KC : IsCompact K := ((isBounded_convexHull).mpr
    (DC.image qc).isBounded).isCompact_closure
  have Knon : K.Nonempty := (DN.image q).mono
    ((subset_convexHull ℝ (q '' D)).trans subset_closure)
  have Kconv : Convex ℝ K := (convex_convexHull ℝ (q '' D)).closure
  have N : ∀ a ∈ K, ∀ i, 0 ≤ a i := by
    intro a ha i
    have H : G ⊆ {a | 0 ≤ a i} := by
      apply convexHull_min
      · rintro b ⟨u,hu,rfl⟩
        exact q0 u hu i
      · intro x hx y hy c d c0 d0 _
        exact add_nonneg (mul_nonneg c0 hx) (mul_nonneg d0 hy)
    exact (closure_minimal H (isClosed_le continuous_const (continuous_apply i))) ha
  have EA a (ha : a ∈ K) : A a = ∑ i,cgRobustCap R (a i) :=
    Finset.sum_congr rfl fun i _ => by rw [max_eq_left (N a ha i)]
  have B : ∀ a ∈ K, A a ≤ S := by
    apply closure_minimal _ (isClosed_le cA continuous_const)
    intro a ha
    change A a ≤ S
    rw [EA a (subset_closure ha)]
    exact (Finset.sum_le_sum (fun i _ =>
      cg_robust_cap_le_min R (a i) Rp (N a (subset_closure ha) i))).trans (cap a ha)
  obtain ⟨a,ha,hm⟩ := KC.exists_isMaxOn Knon cA.continuousOn
  let w := fun i => cgRobustCapWeight R (a i)
  have WB i := cg_robust_cap_weight_bounds R (a i) Rp (N a ha i)
  have capA : ∑ i,cgRobustCap R (a i) ≤ S := by rw [← EA _ ha]; exact B a ha
  refine ⟨w,fun i => ⟨(WB i).1,(WB i).2.1⟩,?_ ,?_⟩
  · calc
      _ ≤ ∑ i,2*(cgRobustCap R (a i))/R := Finset.sum_le_sum (fun i _ => (WB i).2.2.2)
      _ = 2*(∑ i,cgRobustCap R (a i))/R := by simp only [Finset.mul_sum,Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left capA (by norm_num)) Rp.le
  · intro u hu
    have bi : q u ∈ K := subset_closure (subset_convexHull ℝ _ ⟨u,hu,rfl⟩)
    have seg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
        ∑ i,cgRobustCap R (cgRobustMix a (q u) t i) ≤ ∑ i,cgRobustCap R (a i) := by
      have C : (1-t) • a + t • q u ∈ K :=
        Kconv ha bi (sub_nonneg.mpr ht.2) ht.1 (by ring)
      exact (EA _ C).symm.le.trans ((hm C).trans_eq (EA _ ha))
    have L := cg_robust_max_cap_tangent R Rp a (q u) (N a ha) (q0 u hu) seg
    exact L.trans ((Finset.sum_le_sum (fun i _ => (WB i).2.2.1)).trans capA)

end CondGeoVerif.Supplement
end ReplayedModule55

-- CGFollowupRobustGaussCovWeights
section ReplayedModule56
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Uniform clipped moments on a fixed ball control clipped convex mixtures
of unit-direction quadratic forms, with dimension-free constants. -/
theorem cg_robust_clipped_convex_mixture {I K : Type*} [Fintype I] [Fintype K]
    (v : I → EuclideanSpace ℝ K) (R S : ℝ) (S0 : 0 ≤ S)
    (bound : ∀ u : EuclideanSpace ℝ K, ‖u‖ ≤ cgRobustProbeRadius →
      ∑ i,min (R^2) ((inner ℝ u (v i))^2) ≤ S)
    (a : I → ℝ)
    (ma : a ∈ convexHull ℝ (cgRobustQuadratics v '' Metric.closedBall 0 1)) :
    ∑ i,min (R^2) (a i) ≤ S/cgRobustProbeMass := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at ma
  obtain ⟨J,_,w,z,w0,ws,H,eq⟩ := ma
  choose u uB U using H
  have U1 (j : J) : ‖u j‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using uB j
  let μ := stdGaussian (EuclideanSpace ℝ J)
  let Y := cgRobustProbe w u
  let L (i : I) := cgRobustLinear (fun j => Real.sqrt (w j) * inner ℝ (u j) (v i))
  have Aq (i : I) : a i = ∑ j,w j*(inner ℝ (u j) (v i))^2 := by
    have Q := congrFun eq i
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← U,cgRobustQuadratics] using Q.symm
  have Ln (i : I) : ‖L i‖^2 = a i := by
    rw [Aq]
    simp only [L,cg_robust_linear_sq]
    simp_rw [mul_pow,Real.sq_sqrt (w0 _)]
  have form (i : I) (x : EuclideanSpace ℝ J) : inner ℝ (Y x) (v i) = L i x :=
    cg_robust_probe_inner w u x (v i)
  have F := cg_robust_probe_expected_norm w u w0 ws U1
  let G := {x : EuclideanSpace ℝ J | ‖Y x‖ ≤ cgRobustProbeRadius}
  let f (i : I) := G.indicator (fun x => min (R^2) ((L i x)^2))
  have yc : Continuous Y := by unfold Y cgRobustProbe; fun_prop
  have ym : Measurable (fun x => ‖Y x‖) := yc.measurable.norm
  have C (i : I) := cg_robust_gauss_clipped_lower (L i) (fun x => ‖Y x‖) ym (fun x => norm_nonneg _)
    F.1 F.2 R
  have fI (i : I) : Integrable (f i) μ := (C i).1
  have Low (i : I) : cgRobustProbeMass * min (R^2) (a i) ≤ ∫ x,f i x ∂μ := by
    simpa only [Ln] using (C i).2
  have Cap : (∫ x, ∑ i,f i x ∂μ) ≤ S := by
    have P : (∫ x,∑ i : I,f i x ∂μ) ≤ ∫ _ : EuclideanSpace ℝ J,S ∂μ := by
      apply integral_mono (integrable_finsetSum (Finset.univ : Finset I) (fun i _ => fI i)) (integrable_const S)
      intro x
      by_cases hx : x ∈ G
      · have B := bound (Y x) hx
        simpa only [f,Set.indicator_of_mem hx,← form] using B
      · simpa only [f,Set.indicator_of_notMem hx,Finset.sum_const_zero] using S0
    simpa [Measure.real] using P
  rw [le_div_iff₀ cg_robust_probe_mass_pos,mul_comm,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => Low i)).trans ((integral_finsetSum _ (fun i _ => fI i)).symm.le.trans Cap)

set_option maxHeartbeats 1500000 in
theorem cg_robust_common_covariance_from_clipped {I K : Type*} [Fintype I] [Fintype K]
    (v : I → EuclideanSpace ℝ K) (R S : ℝ) (Rp : 0 < R) (S0 : 0 ≤ S)
    (bound : ∀ u : EuclideanSpace ℝ K, ‖u‖ ≤ cgRobustProbeRadius →
      ∑ i,min (R^2) ((inner ℝ u (v i))^2) ≤ S) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, (1-w i)) ≤ 2*(S/cgRobustProbeMass)/(R^2) ∧
      ∀ u : EuclideanSpace ℝ K, ‖u‖ ≤ 1 →
        ∑ i,w i*(inner ℝ u (v i))^2 ≤ S/cgRobustProbeMass := by
  have H := cg_robust_common_weights (Metric.closedBall (0 : EuclideanSpace ℝ K) 1)
    (show (Metric.closedBall (0 : EuclideanSpace ℝ K) 1).Nonempty from ⟨0,by simp⟩)
    (isCompact_closedBall _ _) (cgRobustQuadratics v) (by unfold cgRobustQuadratics; fun_prop)
    (fun _ _ _ => sq_nonneg _) (R^2) (sq_pos_of_pos Rp)
    (S/cgRobustProbeMass) (cg_robust_clipped_convex_mixture v R S S0 bound)
  simpa only [Metric.mem_closedBall,dist_zero_right,cgRobustQuadratics] using H

end CondGeoVerif.Supplement
end ReplayedModule56

-- CGFollowupRobustSharedMean
section ReplayedModule57
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustSignedClip (R p : ℝ) : ℝ := max (-R) (min R p)

theorem cg_robust_signed_clip_weight_le (R p w : ℝ) (Rp : 0 < R)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    w*p ≤ cgRobustSignedClip R p + R*(1-w) + (w*p^2)/R := by
  have E : 0 ≤ w*p^2/R := by positivity
  unfold cgRobustSignedClip
  by_cases a : p < -R
  · rw [min_eq_right (by linarith : p ≤ R),max_eq_left a.le]
    nlinarith [mul_le_mul_of_nonneg_left a.le w0]
  by_cases b : R ≤ p
  · rw [min_eq_left b,max_eq_right (by linarith : -R ≤ R)]
    have H : w*p ≤ w*p^2/R := by
      rw [le_div_iff₀ Rp]
      nlinarith [mul_nonneg (mul_nonneg w0 (Rp.le.trans b)) (sub_nonneg.mpr b)]
    have h : 0 ≤ R*(1-w) := by positivity
    linarith
  · rw [min_eq_right (le_of_not_ge b),max_eq_right (le_of_not_gt a)]
    nlinarith [mul_nonneg (sub_nonneg.mpr w1) (show 0 ≤ p+R by linarith [le_of_not_gt a])]

theorem cg_robust_mean_with_covariance_weights {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : I → E) (w : I → ℝ) (R S L B : ℝ) (Rp : 0 < R)
    (S0 : 0 ≤ S) (L0 : 0 ≤ L) (B0 : 0 ≤ B)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1)
    (loss : ∑ i,(1-w i) ≤ L)
    (clipped : ∀ u : E, ‖u‖ = 1 → ∑ i,cgRobustSignedClip R (inner ℝ u (v i)) ≤ S)
    (cov : ∀ u : E, ‖u‖ = 1 → ∑ i,w i*(inner ℝ u (v i))^2 ≤ B) :
    ‖∑ i,w i • v i‖ ≤ S + R*L + B/R := by
  apply cg_robust_norm_le_unit_test _ _ (by positivity)
  intro u hu
  rw [inner_sum]
  simp only [real_inner_smul_right]
  calc
    _ ≤ ∑ i, (cgRobustSignedClip R (inner ℝ u (v i)) +
        R*(1-w i) + (w i*(inner ℝ u (v i))^2)/R) :=
      Finset.sum_le_sum (fun i _ => cg_robust_signed_clip_weight_le R _ _ Rp (w0 i) (w1 i))
    _ = (∑ i,cgRobustSignedClip R (inner ℝ u (v i))) +
        R*(∑ i,(1-w i)) + (∑ i,w i*(inner ℝ u (v i))^2)/R := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_div]
    _ ≤ _ := add_le_add (add_le_add (clipped u hu)
      (mul_le_mul_of_nonneg_left loss Rp.le)) (div_le_div_of_nonneg_right (cov u hu) Rp.le)

theorem cg_robust_same_weights_from_clipped {I K : Type*} [Fintype I] [Fintype K]
    (v : I → EuclideanSpace ℝ K) (R S T : ℝ) (Rp : 0 < R) (S0 : 0 ≤ S) (T0 : 0 ≤ T)
    (squared : ∀ u : EuclideanSpace ℝ K, ‖u‖ ≤ cgRobustProbeRadius →
      ∑ i,min (R^2) ((inner ℝ u (v i))^2) ≤ S)
    (signed : ∀ u : EuclideanSpace ℝ K, ‖u‖ = 1 →
      ∑ i,cgRobustSignedClip R (inner ℝ u (v i)) ≤ T) :
    let B := S/cgRobustProbeMass
    let L := 2*B/R^2
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, (1-w i)) ≤ L ∧ ‖∑ i,w i • v i‖ ≤ T + R*L + B/R ∧
      ∀ u : EuclideanSpace ℝ K, ‖u‖ ≤ 1 → ∑ i,w i*(inner ℝ u (v i))^2 ≤ B := by
  intro B L
  have B0 : 0 ≤ B := div_nonneg S0 cg_robust_probe_mass_pos.le
  have L0 : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨w, hw, loss, cov⟩ := cg_robust_common_covariance_from_clipped v R S Rp S0 squared
  exact ⟨w,hw,loss,cg_robust_mean_with_covariance_weights v w R T L B Rp T0 L0 B0
    (fun i => (hw i).1) (fun i => (hw i).2) loss signed (fun u hu => cov u hu.le),cov⟩

end CondGeoVerif.Supplement
end ReplayedModule57

-- CGFollowupRobustSignedMoments
section ReplayedModule58
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_signed_clip_abs (R x : ℝ) (R0 : 0 ≤ R) :
    |cgRobustSignedClip R x| ≤ R := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem cg_robust_signed_clip_lip (R x y : ℝ) :
    |cgRobustSignedClip R x-cgRobustSignedClip R y| ≤ |x-y| := by
  unfold cgRobustSignedClip
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  simp only [sub_self,abs_zero,zero_max,abs_nonneg]
  rw [max_eq_right (abs_nonneg (min R x-min R y))]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  simp only [sub_self,abs_zero]
  rw [max_eq_right (abs_nonneg (x-y))]

theorem cg_robust_signed_clip_sq (R x : ℝ) (R0 : 0 ≤ R) :
    (cgRobustSignedClip R x)^2 = cgRobustClippedSq R x := by
  unfold cgRobustSignedClip cgRobustClippedSq
  by_cases a : x < -R
  · rw [min_eq_right (by linarith : x ≤ R),max_eq_left a.le,
      min_eq_right (by nlinarith [mul_nonneg (show 0 ≤ -x-R by linarith) (show 0 ≤ -x+R by linarith)] : R^2 ≤ x^2)]
    ring
  by_cases b : R ≤ x
  · rw [min_eq_left b,max_eq_right (by linarith : -R ≤ R),
      min_eq_right (pow_le_pow_left₀ R0 b 2)]
  · have l : -R ≤ x := le_of_not_gt a
    have r : x ≤ R := le_of_not_ge b
    rw [min_eq_right r,max_eq_right l,min_eq_left]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨l,r⟩) 2

theorem cg_robust_signed_clip_bias (R x : ℝ) (Rp : 0 < R) :
    cgRobustSignedClip R x ≤ x + x^2/R := by
  have E : 0 ≤ x^2/R := by positivity
  unfold cgRobustSignedClip
  apply max_le _ ((min_le_right _ _).trans (le_add_of_nonneg_right E))
  by_cases h : -R ≤ x
  · linarith
  · have P : -x ≤ x^2/R := by
      rw [le_div_iff₀ Rp]
      nlinarith [mul_nonneg (show 0 ≤ -x by linarith [lt_of_not_ge h])
        (show 0 ≤ -x-R by linarith [lt_of_not_ge h])]
    linarith

noncomputable def cgSignedScore {d : ℕ} (R : ℝ) (u μ x : Vec d) : ℝ :=
  cgRobustSignedClip R (inner ℝ u (x-μ))

theorem cg_robust_signed_integral_moments {d : ℕ} (P : Measure (Vec d))
    [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P) (u : Vec d) (R : ℝ) (Rp : 0 < R) :
    let g := cgSignedScore R u (popMean P)
    Integrable g P ∧ (∫ x,g x ∂P) ≤ ‖u‖^2/R ∧ (∫ x,(g x)^2 ∂P) ≤ ‖u‖^2 := by
  intro g
  let p (x : Vec d) := inner ℝ u (x-popMean P)
  have pcont : Continuous p := by unfold p; fun_prop
  have hp := hP.1.sub (memLp_const (popMean P))
  have hi := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  have Ip : Integrable (fun x => (p x)^2) P := by
    apply (hi.const_mul (‖u‖^2)).mono' (pcont.pow 2).aestronglyMeasurable
    filter_upwards with x
    have H := abs_real_inner_le_norm u (x - popMean P)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have L := mul_self_le_mul_self (abs_nonneg _) H
    simpa [p,pow_two,abs_mul_abs_self,mul_assoc,mul_left_comm,mul_comm] using L
  have hp1 : Integrable (fun x : Vec d => x-popMean P) P :=
    (memLp_one_iff_integrable).mp (hp.mono_exponent (by norm_num))
  have Ip1 : Integrable p P := hp1.const_inner u
  have uI : Integrable (fun x : Vec d => x) P := (memLp_one_iff_integrable).mp
    (hP.1.mono_exponent (by norm_num))
  have pZero : ∫ x,p x ∂P = 0 := by
    dsimp [p]
    rw [integral_inner hp1 u,integral_sub uI (integrable_const _),integral_const]
    simp [Measure.real,popMean]
  have gC : Continuous g := by unfold g cgSignedScore cgRobustSignedClip; fun_prop
  have gI := cg_integrable_real_of_abs_bound P g R gC.measurable
    (fun x => cg_robust_signed_clip_abs R (p x) Rp.le)
  refine ⟨gI,?_,?_⟩
  · have A := integral_mono gI (Ip1.add (Ip.div_const R))
      (fun x => cg_robust_signed_clip_bias R (p x) Rp)
    simp only [Pi.add_apply,Pi.div_apply] at A
    rw [integral_add Ip1 (Ip.div_const R),pZero,zero_add,integral_div] at A
    exact A.trans (div_le_div_of_nonneg_right (by simpa only [p,one_mul] using hP.2 u) Rp.le)
  · have E (x : Vec d) : (g x)^2 = cgClippedScore R u (popMean P) x :=
      cg_robust_signed_clip_sq R (p x) Rp.le
    simp_rw [E]
    exact (cg_robust_clipped_sq_integral_moments P hP u R).2.2.1

end CondGeoVerif.Supplement
end ReplayedModule58

-- CGFollowupRobustSignedExpected
section ReplayedModule59
open MeasureTheory DoubleCorrRME Finset
open scoped ENNReal BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_robust_signed_mean_finite {ι τ : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : Finset τ) (hne : T.Nonempty) (u : τ → Vec d) (R C : ℝ)
    (Rp : 0 < R) (C0 : 0 ≤ C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P) :
    let Q := Measure.pi fun _ : ι => P
    let g := fun t => cgSignedScore R (u t) (popMean P)
    (∫ y, cgRobustMaxScore T hne g y ∂Q) ≤ (Fintype.card ι : ℝ)*C^2/R +
       (2*C)*Real.sqrt ((Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P)) := by
  intro Q g
  have ψc : Continuous (cgRobustSignedClip R) := by unfold cgRobustSignedClip; fun_prop
  have Gm (t : τ) : Measurable (g t) := by
    have H : Continuous (g t) := by unfold g cgSignedScore cgRobustSignedClip; fun_prop
    exact H.measurable
  have Gi (t : τ) : Integrable (g t) P := (cg_robust_signed_integral_moments P hP (u t) R Rp).1
  have ge (t : τ) (ht : t ∈ T) : (∫ x,g t x ∂P) ≤ C^2/R :=
    (cg_robust_signed_integral_moments P hP (u t) R Rp).2.1.trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (dir t ht) 2) Rp.le)
  have S := cg_robust_finite_symmetrization P T hne (fun _ : ι => g) (fun _ => Gm) (fun _ => Gi)
  have I := cg_robust_lipschitz_expected_complexity (ι:=ι) T hne u (cgRobustSignedClip R) ψc R 1 C
    (fun a => cg_robust_signed_clip_abs R a Rp.le) zero_le_one
    (fun a b => by simpa only [one_mul] using cg_robust_signed_clip_lip R a b) C0 dir P hP
  let A (t : τ) (y : ι → Vec d) := ∑ i,g t (y i)
  let B (t : τ) (y : ι → Vec d) := ∑ i,(g t (y i)-(∫ z,g t z ∂P))
  let M := (Fintype.card ι : ℝ)*(C^2/R)
  let G (y : ι → Vec d) := T.sup' hne (fun t => B t y)
  have ai i t : Integrable (fun y : ι → Vec d => g t (y i)) Q :=
    (measurePreserving_eval (fun _ : ι => P) i).integrable_comp_of_integrable (Gi t)
  have ZA : Integrable (cgRobustMaxScore T hne g) Q :=
    cg_integrable_finset_sup Q T hne A (fun t _ => integrable_finsetSum _ (fun i _ => ai i t))
  have GA : Integrable G Q := cg_integrable_finset_sup Q T hne B (fun t _ =>
    integrable_finsetSum _ (fun i _ => (ai i t).sub (integrable_const _)))
  have expG : (∫ y,G y ∂Q) ≤ (2*C)*Real.sqrt ((Fintype.card ι : ℝ)*(∫ z,‖z-popMean P‖^2 ∂P)) := by
    apply S.trans
    rw [← integral_const_mul]
    exact (mul_le_mul_of_nonneg_left I (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)
  have mez y : cgRobustMaxScore T hne g y ≤ M+G y := by
    apply Finset.sup'_le
    intro t ht
    have A : (∑ i,g t (y i)) = B t y + (Fintype.card ι : ℝ)*(∫ z,g t z ∂P) := by
      dsimp [B]
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    rw [A,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (ge t ht) (by positivity))
      (Finset.le_sup' (fun t => B t y) ht)
  have D := integral_mono ZA ((integrable_const M).add GA) mez
  change _ ≤ ∫ y,M+G y ∂Q at D
  rw [integral_add (integrable_const M) GA,integral_const] at D
  simp [Measure.real] at D
  exact D.trans ((add_le_add (le_refl M) expG).trans_eq (by unfold M; ring))

set_option maxHeartbeats 1500000 in
theorem cg_robust_signed_tail_finite {τ : Type*} {d : ℕ} (T : Finset τ) (hne : T.Nonempty)
    (u : τ → Vec d) (R : ℝ) (Rp : 0 < R) (dir : ∀ t ∈ T, ‖u t‖ ≤ 1)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P)
    (n : ℕ) (q : ℝ) (qp : 0 < q) :
    let Q := Measure.pi fun _ : Fin n => P
    let W := Real.sqrt ((n:ℝ)*(∫ z,‖z-popMean P‖^2 ∂P))
    let E := (n:ℝ)/R+2*W
    let H := (n:ℝ)+4*R*W
    let B := E+4*((n:ℝ)+H*(Real.exp 1-1))/(2*R)+2*R*Real.log (1/q)
    Q {z | B ≤ T.sup' hne (fun t => ∑ i : Fin n,cgSignedScore R (u t) (popMean P) (z i))} ≤ ENNReal.ofReal q := by
  intro Q W E H B
  let g := fun t => cgSignedScore R (u t) (popMean P)
  have Gm (t : τ) : Measurable (g t) := by
    have C : Continuous (g t) := by unfold g cgSignedScore cgRobustSignedClip; fun_prop
    exact C.measurable
  have Gb t x : |g t x| ≤ R := cg_robust_signed_clip_abs R _ Rp.le
  have GV t (ht : t ∈ T) : (∫ x,(g t x)^2 ∂P) ≤ 1 :=
    (cg_robust_signed_integral_moments P hP (u t) R Rp).2.2.trans
      (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (dir t ht) 2)
  have ZE : (∫ z,cgRobustMaxScore (ι:=Fin n) T hne g z ∂Q) ≤ E := by
    have K := cg_robust_signed_mean_finite (ι:=Fin n) T hne u R 1 Rp zero_le_one dir P hP
    simpa only [Fintype.card_fin,one_pow,mul_one] using K
  have U (t : τ) (x : Vec d) : (g t x)^2 = cgClippedScore R (u t) (popMean P) x :=
    cg_robust_signed_clip_sq R _ Rp.le
  have UE : (∫ z,cgRobustMaxScore (ι:=Fin n) T hne (fun t x => (g t x)^2) z ∂Q) ≤ H := by
    simp only [cgRobustMaxScore,U]
    have K := (cg_robust_clipped_max_mean (ι:=Fin n) T hne u R 1 Rp.le zero_le_one dir P hP).1
    simpa only [Fintype.card_fin,one_pow,mul_one] using K
  have K := cg_robust_max_signed_tail T hne g P n R 1 E H q Rp zero_le_one
    (by unfold H; positivity) qp Gm Gb GV ZE UE
  simpa only [B,cgRobustMaxScore,mul_one] using K

end CondGeoVerif.Supplement
end ReplayedModule59

-- CGFollowupRobustDenseMarkov
section ReplayedModule60
open MeasureTheory Set Finset TopologicalSpace
open scoped ENNReal BigOperators
namespace CondGeoVerif.Supplement

theorem cg_dense_tail_with_anchor {X U : Type*} [MeasurableSpace X] [TopologicalSpace U]
    [SeparableSpace U] [Nonempty U] (P : Measure X) (F : U → X → ℝ)
    (fm : ∀ u, Measurable (F u)) (fc : ∀ x, Continuous (fun u => F u x))
    (b : ℝ) (p : ℝ≥0∞) (u₀ : U)
    (h : ∀ (T : Finset ℕ) (hne : T.Nonempty) (u : ℕ → U), (∃ i ∈ T, u i = u₀) →
      P {x | b ≤ T.sup' hne (fun i => F (u i) x)} ≤ p) :
    MeasurableSet {x | ∃ u, b < F u x} ∧ P {x | ∃ u, b < F u x} ≤ p := by
  apply cg_dense_tail_from_finite P F fm fc b p
  intro T hn u
  let e : ℕ ↪ ℕ := ⟨Nat.succ,fun _ _ h => Nat.succ.inj h⟩
  let T' := insert 0 (T.map e)
  have hn' : T'.Nonempty := ⟨0,mem_insert_self ..⟩
  let v : ℕ → U := fun i => Nat.casesOn i u₀ u
  apply (measure_mono ?_).trans (h T' hn' v ⟨0,mem_insert_self ..,rfl⟩)
  intro x hx
  change b ≤ T.sup' hn (fun i => F (u i) x) at hx
  apply hx.trans
  apply Finset.sup'_le
  intro i hi
  have E : e i ∈ T' := mem_insert_of_mem (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  exact Finset.le_sup' (fun i => F (v i) x) E

theorem cg_measure_tail_markov_four {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (f : X → ℝ) (B : ℝ) (Bp : 0 < B)
    (fI : Integrable f Q) (f0 : ∀ x, 0 ≤ f x) (E : (∫ x,f x ∂Q) ≤ B) :
    Q {z | 4*B ≤ f z} ≤ ENNReal.ofReal (1/4) := by
  have H := (mul_meas_ge_le_integral_of_nonneg (μ:=Q) (ae_of_all Q f0) fI (4*B)).trans E
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  change Q.real {z | 4*B ≤ f z} ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 4*B by positivity)
  convert H using 1 <;> ring

theorem cg_robust_max_score_markov {τ X : Type*} [MeasurableSpace X]
    (T : Finset τ) (hne : T.Nonempty) (g : τ → X → ℝ) (P : Measure X)
    [IsProbabilityMeasure P] (n : ℕ) (R B : ℝ) (Bp : 0 < B)
    (Gm : ∀ t, Measurable (g t)) (Gb : ∀ t x, |g t x| ≤ R)
    (nonneg : ∀ z, 0 ≤ cgRobustMaxScore (ι:=Fin n) T hne g z)
    (ZE : (∫ z, cgRobustMaxScore (ι:=Fin n) T hne g z ∂(Measure.pi fun _ : Fin n => P)) ≤ B) :
    let Q := Measure.pi fun _ : Fin n => P
    Q {z | 4*B ≤ cgRobustMaxScore (ι:=Fin n) T hne g z} ≤ ENNReal.ofReal (1/4) := by
  intro Q
  apply cg_measure_tail_markov_four Q _ B Bp _ nonneg ZE
  refine cg_integrable_real_of_abs_bound Q _ ((n:ℝ)*R)
    (cg_robust_max_score_measurable T hne g Gm) (fun z => ?_)
  simpa only [Fintype.card_fin] using cg_robust_max_score_abs_bound T hne g R Gb z

theorem cg_log_half_confidence {q : ℝ} (qp : 0 < q) (qt : q ≤ 1/2) :
    Real.log (1/(q/2)) ≤ 2*Real.log (1/q) := by
  have A : (2:ℝ) ≤ 1/q := by
    apply (le_div_iff₀ qp).mpr
    linarith
  have B : Real.log 2 ≤ Real.log (1/q) := Real.log_le_log (by norm_num) A
  rw [show 1/(q/2)=2*(1/q) by ring,Real.log_mul (by norm_num) (one_div_ne_zero qp.ne')]
  linarith

end CondGeoVerif.Supplement
end ReplayedModule60

-- CGFollowupRobustConfidence
section ReplayedModule61
open MeasureTheory DoubleCorrRME Finset Set TopologicalSpace
open scoped ENNReal BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_robust_cov_confidence_finite {τ : Type*} {d : ℕ} (T : Finset τ) (hne : T.Nonempty)
    (u : τ → Vec d) (R C : ℝ) (Rp : 0 < R) (Cp : 0 < C) (dir : ∀ t ∈ T, ‖u t‖ ≤ C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P)
    (n : ℕ) (np : 0 < n) (q : ℝ) (qp : 0 < q) (qt : q < 1) :
    let Q := Measure.pi fun _ : Fin n => P
    let W := Real.sqrt ((n:ℝ)*(∫ z,‖z-popMean P‖^2 ∂P))
    let H := (n:ℝ)*C^2+4*R*C*W
    let B := 4*H+2*R^2*Real.log (1/q)
    Q {z | B ≤ T.sup' hne (fun t => ∑ i : Fin n,cgClippedScore R (u t) (popMean P) (z i))}
      ≤ ENNReal.ofReal (q/2) := by
  intro Q W H B
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have Hp : 0 < H := by unfold H; positivity
  have lp : 0 ≤ Real.log (1/q) := Real.log_nonneg ((le_div_iff₀ qp).mpr (by linarith))
  by_cases a : q ≤ 1/2
  · have K := cg_robust_clipped_tail_finite T hne u R C Rp Cp.le dir P hP n (q/2) (by positivity)
    apply (measure_mono ?_).trans K
    intro z hz
    change B ≤ _ at hz
    apply le_trans _ hz
    change (Real.exp 1-1)*H+R^2*Real.log (1/(q/2)) ≤ B
    have H₁ := mul_le_mul_of_nonneg_right (show Real.exp 1-1 ≤ 4 by linarith [Real.exp_one_lt_three]) Hp.le
    have H₂ := mul_le_mul_of_nonneg_left (cg_log_half_confidence qp a) (sq_nonneg R)
    dsimp [B]
    linarith
  · let g := fun t => cgClippedScore R (u t) (popMean P)
    have Gm t : Measurable (g t) := by
      have C : Continuous (g t) := by unfold g cgClippedScore cgRobustClippedSq; fun_prop
      exact C.measurable
    have G0 (t : τ) (x : Vec d) : 0 ≤ g t x := le_min (sq_nonneg _) (sq_nonneg _)
    have Gb t x : |g t x| ≤ R^2 := (abs_of_nonneg (G0 t x)).trans_le (min_le_right _ _)
    have An z : 0 ≤ cgRobustMaxScore (ι:=Fin n) T hne g z := by
      obtain ⟨t,ht⟩ := hne
      exact (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => G0 t (z i))).trans
        (Finset.le_sup' (fun t => ∑ i : Fin n,g t (z i)) ht)
    have E : (∫ z,cgRobustMaxScore (ι:=Fin n) T hne g z ∂Q) ≤ H := by
      have K := (cg_robust_clipped_max_mean (ι:=Fin n) T hne u R C Rp.le Cp.le dir P hP).1
      simpa only [Fintype.card_fin,cgRobustMaxScore] using K
    have K := cg_robust_max_score_markov T hne g P n (R^2) H Hp Gm Gb An E
    apply le_trans _ (ENNReal.ofReal_le_ofReal (show (1:ℝ)/4 ≤ q/2 by linarith [lt_of_not_ge a]))
    apply (measure_mono ?_).trans K
    intro z hz
    change B ≤ _ at hz
    apply le_trans _ hz
    change 4*H ≤ 4*H+2*R^2*Real.log (1/q)
    exact le_add_of_nonneg_right (by positivity)

set_option maxHeartbeats 1500000 in
theorem cg_robust_mean_confidence_finite {τ : Type*} {d : ℕ} (T : Finset τ) (hne : T.Nonempty)
    (u : τ → Vec d) (R : ℝ) (Rp : 0 < R) (dir : ∀ t ∈ T, ‖u t‖ ≤ 1)
    (anchor : ∃ t ∈ T, u t = 0)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P)
    (n : ℕ) (np : 0 < n) (q : ℝ) (qp : 0 < q) (qt : q < 1) :
    let Q := Measure.pi fun _ : Fin n => P
    let W := Real.sqrt ((n:ℝ)*(∫ z,‖z-popMean P‖^2 ∂P))
    let B := 8*(n:ℝ)/R+32*W+4*R*Real.log (1/q)
    Q {z | B ≤ T.sup' hne (fun t => ∑ i : Fin n,cgSignedScore R (u t) (popMean P) (z i))}
      ≤ ENNReal.ofReal (q/2) := by
  intro Q W B
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have W0 : 0 ≤ W := Real.sqrt_nonneg _
  have lp : 0 ≤ Real.log (1/q) := Real.log_nonneg ((le_div_iff₀ qp).mpr (by linarith))
  by_cases a : q ≤ 1/2
  · have K := cg_robust_signed_tail_finite T hne u R Rp dir P hP n (q/2) (by positivity)
    apply (measure_mono ?_).trans K
    intro z hz
    change B ≤ _ at hz
    apply le_trans _ hz
    let E := (n:ℝ)/R+2*W
    let H := (n:ℝ)+4*R*W
    change E+4*((n:ℝ)+H*(Real.exp 1-1))/(2*R)+2*R*Real.log (1/(q/2)) ≤ B
    have L := mul_le_mul_of_nonneg_left (cg_log_half_confidence qp a) (by positivity : 0 ≤ 2*R)
    have expb := mul_le_mul_of_nonneg_left (show Real.exp 1-1 ≤ 2 by linarith [Real.exp_one_lt_three])
      (show 0 ≤ H by unfold H; positivity)
    have D := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (n:ℝ)) expb) (by norm_num : (0:ℝ)≤4)) (by positivity : 0 ≤ 2*R)
    have F : 4*((n:ℝ)+H*2)/(2*R)=6*(n:ℝ)/R+16*W := by
      dsimp [H]
      field_simp [Rp.ne']
      <;> ring
    rw [F,show 6*(n:ℝ)/R=6*((n:ℝ)/R) by ring] at D
    dsimp [E,B]
    rw [show 8*(n:ℝ)/R=8*((n:ℝ)/R) by ring]
    nlinarith only [L,D,(div_pos nr Rp).le,W0]
  · let g := fun t => cgSignedScore R (u t) (popMean P)
    let E := (n:ℝ)/R+2*W
    have Ep : 0 < E := by unfold E; positivity
    have Gm t : Measurable (g t) := by
      have C : Continuous (g t) := by unfold g cgSignedScore cgRobustSignedClip; fun_prop
      exact C.measurable
    have Gb t x : |g t x| ≤ R := cg_robust_signed_clip_abs R _ Rp.le
    have An z : 0 ≤ cgRobustMaxScore (ι:=Fin n) T hne g z := by
      obtain ⟨t,ht,Z⟩ := anchor
      have A := Finset.le_sup' (fun t => ∑ i : Fin n,g t (z i)) ht
      have E : (∑ i : Fin n,g t (z i)) = 0 := by
        simp [g,cgSignedScore,Z,cgRobustSignedClip,min_eq_right Rp.le,
          max_eq_right (neg_nonpos.mpr Rp.le)]
      rw [E] at A
      exact A
    have ZE : (∫ z,cgRobustMaxScore (ι:=Fin n) T hne g z ∂Q) ≤ E := by
      have K := cg_robust_signed_mean_finite (ι:=Fin n) T hne u R 1 Rp zero_le_one dir P hP
      simpa only [Fintype.card_fin,one_pow,mul_one] using K
    have K := cg_robust_max_score_markov T hne g P n R E Ep Gm Gb An ZE
    apply le_trans _ (ENNReal.ofReal_le_ofReal (show (1:ℝ)/4 ≤ q/2 by linarith [lt_of_not_ge a]))
    apply (measure_mono ?_).trans K
    intro z hz
    change B ≤ _ at hz
    apply le_trans _ hz
    change 4*E ≤ B
    dsimp [E,B]
    rw [show 8*(n:ℝ)/R=8*((n:ℝ)/R) by ring]
    nlinarith only [(div_pos nr Rp).le,W0,mul_nonneg Rp.le lp]

end CondGeoVerif.Supplement
end ReplayedModule61

-- CGFollowupRobustJointConfidence
section ReplayedModule62
open MeasureTheory Set Finset DoubleCorrRME TopologicalSpace
open scoped BigOperators ENNReal RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
theorem cg_robust_joint_clipped_confidence {d : ℕ} (R C : ℝ) (Rp : 0 < R) (Cp : 0 < C)
    (P : Measure (Vec d)) [IsProbabilityMeasure P] (hP : IsBoundedCovLaw P)
    (n : ℕ) (np : 0 < n) (q : ℝ) (qp : 0 < q) (qt : q < 1) :
    let Q := Measure.pi fun _ : Fin n => P
    let W := Real.sqrt ((n:ℝ)*(∫ z,‖z-popMean P‖^2 ∂P))
    let S := 4*((n:ℝ)*C^2+4*R*C*W)+2*R^2*Real.log (1/q)
    let T := 8*(n:ℝ)/R+32*W+4*R*Real.log (1/q)
    ∃ G : Set (Fin n → Vec d), MeasurableSet G ∧ ENNReal.ofReal (1-q) ≤ Q G ∧
      ∀ z ∈ G,
        (∀ u : Vec d, ‖u‖ ≤ C → ∑ i : Fin n,cgClippedScore R u (popMean P) (z i) ≤ S) ∧
        (∀ u : Vec d, ‖u‖ ≤ 1 → ∑ i : Fin n,cgSignedScore R u (popMean P) (z i) ≤ T) := by
  intro Q W S T
  let U := {u : Vec d // ‖u‖ ≤ C}
  let V := {u : Vec d // ‖u‖ ≤ 1}
  letI : Nonempty U := ⟨⟨0,by simpa using Cp.le⟩⟩
  let v₀ : V := ⟨0,by simp⟩
  letI : Nonempty V := ⟨v₀⟩
  let F (u : U) (x : Fin n → Vec d) := ∑ i,cgClippedScore R u.1 (popMean P) (x i)
  let H (u : V) (x : Fin n → Vec d) := ∑ i,cgSignedScore R u.1 (popMean P) (x i)
  have fC x : Continuous (fun u : U => F u x) := by
    have H : Continuous (fun u : Vec d => ∑ i : Fin n,cgClippedScore R u (popMean P) (x i)) := by
      unfold cgClippedScore cgRobustClippedSq; fun_prop
    exact H.comp continuous_subtype_val
  have fM (u : U) : Measurable (F u) := by
    let v : Vec d := u.1
    have H : Continuous (fun z : Fin n → Vec d => ∑ i : Fin n,cgClippedScore R v (popMean P) (z i)) := by
      unfold cgClippedScore cgRobustClippedSq; fun_prop
    exact H.measurable
  have hC x : Continuous (fun u : V => H u x) := by
    have H : Continuous (fun u : Vec d => ∑ i : Fin n,cgSignedScore R u (popMean P) (x i)) := by
      unfold cgSignedScore cgRobustSignedClip; fun_prop
    exact H.comp continuous_subtype_val
  have hM (u : V) : Measurable (H u) := by
    let v : Vec d := u.1
    have H : Continuous (fun z : Fin n → Vec d => ∑ i : Fin n,cgSignedScore R v (popMean P) (z i)) := by
      unfold cgSignedScore cgRobustSignedClip; fun_prop
    exact H.measurable
  have FB (J : Finset ℕ) (hne : J.Nonempty) (u : ℕ → U) :
      Q {x | S ≤ J.sup' hne (fun i => F (u i) x)} ≤ ENNReal.ofReal (q/2) :=
    cg_robust_cov_confidence_finite J hne (fun i => (u i).1) R C Rp Cp (fun i _ => (u i).2) P hP n np q qp qt
  have HB (J : Finset ℕ) (hne : J.Nonempty) (u : ℕ → V) (a : ∃ i ∈ J, u i = v₀) :
      Q {x | T ≤ J.sup' hne (fun i => H (u i) x)} ≤ ENNReal.ofReal (q/2) := by
    obtain ⟨i,hi,E⟩ := a
    exact cg_robust_mean_confidence_finite J hne (fun i => (u i).1) R Rp (fun i _ => (u i).2)
      ⟨i,hi,congrArg Subtype.val E⟩ P hP n np q qp qt
  let A := {x | ∃ u : U, S < F u x}
  let D := {x | ∃ u : V, T < H u x}
  obtain ⟨AM,AP⟩ := cg_dense_tail_from_finite Q F fM fC S (ENNReal.ofReal (q/2)) FB
  obtain ⟨DM,DP⟩ := cg_dense_tail_with_anchor Q H hM hC T (ENNReal.ofReal (q/2)) v₀ HB
  have AQ : Q (A∪D) ≤ ENNReal.ofReal q := by
    apply (measure_union_le A D).trans
    apply (add_le_add AP DP).trans_eq
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),show q/2+q/2=q by ring]
  refine ⟨(A∪D)ᶜ, (AM.union DM).compl,?_,?_⟩
  · rw [measure_compl (AM.union DM) (measure_ne_top _ _), measure_univ,
      ENNReal.ofReal_sub 1 qp.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left AQ _
  · intro z hz
    constructor
    · intro u hu
      by_contra! h
      exact hz (Or.inl ⟨⟨u,hu⟩,h⟩)
    · intro u hu
      by_contra! h
      exact hz (Or.inr ⟨⟨u,hu⟩,h⟩)

end CondGeoVerif.Supplement
end ReplayedModule62

-- CGFollowupRobustTuning
section ReplayedModule63
open DoubleCorrRME Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

noncomputable def cgRobustTuneK (D : ℝ) : ℝ := 16*D
noncomputable def cgRobustTuneC (D : ℝ) : ℝ :=
  32*D + 4*Real.sqrt (2*D*(1+2*cgRobustTuneK D)) +
    Real.sqrt (8*D*(1+2*cgRobustTuneK D)+1)

theorem cg_robust_tuning_pos (D : ℝ) (D1 : 1 ≤ D) :
    0 < cgRobustTuneK D ∧ 0 < cgRobustTuneC D := by
  have Dp : 0 < D := by linarith
  constructor <;> simp only [cgRobustTuneC,cgRobustTuneK] <;> positivity

set_option maxHeartbeats 1500000 in
theorem cg_robust_tuning {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (x : ι → Vec d) (μ : Vec d) (D e h l : ℝ)
    (D1 : 1 ≤ D) (ep : 0 < e) (es : e < 1/2) (h0 : 0 ≤ h) (l0 : 0 ≤ l)
    (el : cgRobustTuneK D*l ≤ e)
    (B T : ℝ) (B0 : 0 ≤ B) (T0 : 0 ≤ T)
    (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i) (w1 : ∀ i, w i ≤ 1) :
    let k := Real.sqrt e
    let X := k+h
    let K := cgRobustTuneK D
    let R := K*X/e
    B ≤ D*(1+R*h+R^2*l) →
    T ≤ D*(1/R+h+R*l) →
    (∑ i, (1-w i)) ≤ (Fintype.card ι : ℝ)*(2*B/R^2) →
    (‖∑ i, w i • (x i - μ)‖ ≤ (Fintype.card ι : ℝ)*(T+3*B/R)) →
    (∀ u : Vec d, ‖u‖=1 → ∑ i,w i*(inner ℝ u (x i-μ))^2 ≤ (Fintype.card ι : ℝ)*B) →
    ∃ J : Finset ι, (1-e)*(Fintype.card ι : ℝ) ≤ J.card ∧
      IsStable x J e (cgRobustTuneC D * X) μ 1 := by
  intro k X K R HB HT wloss wmean wcov
  have Dp : 0 < D := by linarith
  have kp : 0 < k := Real.sqrt_pos.2 ep
  have ksq : k^2=e := Real.sq_sqrt ep.le
  have Kp : 0 < K := (cg_robust_tuning_pos D D1).1
  have K1 : 1 ≤ K := by dsimp [K,cgRobustTuneK]; linarith
  have kX : k ≤ X := le_add_of_nonneg_right h0
  have hX : h ≤ X := le_add_of_nonneg_left kp.le
  have Xp : 0 < X := kp.trans_le kX
  have Rp : 0 < R := by dsimp [R]; positivity
  have Re : R*e=K*X := div_mul_cancel₀ _ ep.ne'
  have r1 : 1/R ≤ k/K := by
    apply (div_le_div_iff₀ Rp Kp).mpr
    simp only [one_mul]
    apply le_of_mul_le_mul_right _ ep
    calc
      K*e = K*(k*k) := by rw [← ksq,pow_two]
      _ ≤ K*(k*X) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left kX kp.le) Kp.le
      _ = k*R*e := by rw [mul_assoc,Re]; ring
  have r2 : h/R ≤ e/K := by
    apply (div_le_div_iff₀ Rp Kp).mpr
    calc
      h*K = K*h := mul_comm _ _
      _ ≤ K*X := mul_le_mul_of_nonneg_left hX Kp.le
      _ = e*R := (mul_comm e R).trans Re |>.symm
  have r3 : 1/R^2 ≤ e/K^2 := by
    have H := pow_le_pow_left₀ (one_div_nonneg.mpr Rp.le) r1 2
    simpa only [div_pow,one_pow,ksq] using H
  have rl : R*l ≤ X := by
    apply le_of_mul_le_mul_right _ Kp
    calc
      R*l*K = R*(K*l) := by ring
      _ ≤ R*e := mul_le_mul_of_nonneg_left el Rp.le
      _ = X*K := Re.trans (mul_comm _ _)
  have lB : l ≤ e/K := (le_div_iff₀ Kp).mpr (by simpa only [mul_comm l K] using el)
  have ks : e/K^2 ≤ e/K := by
    apply div_le_div_of_nonneg_left ep.le Kp
    nlinarith [mul_nonneg (sub_nonneg.mpr K1) Kp.le]
  have Xsum : 1/R+h+R*l ≤ 2*X := by
    have H : k/K ≤ k := (div_le_iff₀ Kp).mpr (by nlinarith [mul_nonneg kp.le (sub_nonneg.mpr K1)])
    change 1/R+h+R*l ≤ 2*(k+h)
    linarith [r1.trans H,rl]
  have Bdiv : B/R ≤ D*(1/R+h+R*l) := by
    apply (div_le_iff₀ Rp).mpr
    exact HB.trans_eq (by field_simp [Rp.ne'] <;> ring)
  have A0 : 0 ≤ T+3*B/R := by positivity
  have Ab : T+3*B/R ≤ 8*D*X := by
    have H := mul_le_mul_of_nonneg_left Xsum Dp.le
    rw [show 3*B/R=3*(B/R) by ring]
    nlinarith only [HT,Bdiv,H]
  have Loss : 2*B/R^2 ≤ e/2 := by
    have HB' : B/R^2 ≤ D*(1/R^2+h/R+l) := by
      apply (div_le_iff₀ (sq_pos_of_pos Rp)).mpr
      exact HB.trans_eq (by field_simp [Rp.ne'] <;> ring)
    have L := add_le_add (add_le_add (r3.trans ks) r2) lB
    have LB := HB'.trans (mul_le_mul_of_nonneg_left L Dp.le)
    have LE : D*(e/K+e/K+e/K) = 3*e/16 := by
      dsimp [K,cgRobustTuneK]
      field_simp [Dp.ne']
      <;> ring
    rw [LE] at LB
    convert (show 2*(B/R^2) ≤ e/2 by linarith) using 1 <;> ring
  have Qb : e*B ≤ (D*(1+2*K))*X^2 := by
    have c0 := pow_le_pow_left₀ kp.le kX 2
    rw [ksq] at c0
    have c1 : (K*X)*h ≤ (K*X)*X := mul_le_mul_of_nonneg_left hX (by positivity)
    have c2 : (K*X)*(R*l) ≤ (K*X)*X := mul_le_mul_of_nonneg_left rl (by positivity)
    calc
      _ ≤ e*(D*(1+R*h+R^2*l)) := mul_le_mul_of_nonneg_left HB ep.le
      _ = D*(e+(K*X)*h+(K*X)*(R*l)) := by linear_combination D*(h+R*l)*Re
      _ ≤ _ := by
        have J := mul_le_mul_of_nonneg_left (add_le_add (add_le_add c0 c1) c2) Dp.le
        nlinarith only [J]
  obtain ⟨J,Jl,Js⟩ := cg_robust_pooled_stable_from_weights x μ w w0 w1 e (T+3*B/R) B
    ep es A0 B0 (wloss.trans (by
      have H := mul_le_mul_of_nonneg_left Loss (by positivity : 0 ≤ (Fintype.card ι : ℝ))
      linarith)) wmean wcov
  refine ⟨J,Jl,?_⟩
  let L := cgRobustTuneC D * X
  let F := 4*(T+3*B/R+Real.sqrt (2*e)*Real.sqrt B)+Real.sqrt (e*(8*B+1))
  have DQ : 0 ≤ D*(1+2*K) := by positivity
  have S1 : Real.sqrt (2*e)*Real.sqrt B ≤ Real.sqrt (2*D*(1+2*K))*X := by
    rw [← Real.sqrt_mul (by positivity)]
    have J := Real.sqrt_le_sqrt (show (2*e)*B ≤ (2*D*(1+2*K))*X^2 by linarith only [Qb])
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*D*(1+2*K)),Real.sqrt_sq_eq_abs,abs_of_pos Xp] at J
    exact J
  have S2 : Real.sqrt (e*(8*B+1)) ≤ Real.sqrt (8*D*(1+2*K)+1)*X := by
    have c0 := pow_le_pow_left₀ kp.le kX 2
    rw [ksq] at c0
    have J := Real.sqrt_le_sqrt (show e*(8*B+1) ≤ (8*D*(1+2*K)+1)*X^2 by
      linarith only [Qb,c0])
    rwa [Real.sqrt_mul (by positivity : 0 ≤ 8*D*(1+2*K)+1),Real.sqrt_sq_eq_abs,abs_of_pos Xp] at J
  have FL : F ≤ L := by
    dsimp [F,L,cgRobustTuneC]
    have Kt : K = cgRobustTuneK D := rfl
    rw [← Kt]
    linarith only [Ab,S1,S2]
  have F0 : 0 ≤ F := by dsimp [F]; positivity
  intro Y Yj Yn Yl
  have V := Js Y Yj Yn Yl
  have sq := pow_le_pow_left₀ F0 FL 2
  exact ⟨V.1.trans FL,V.2.trans (div_le_div_of_nonneg_right sq ep.le)⟩

end CondGeoVerif.Supplement
end ReplayedModule63

-- CGFollowupRobustPooledOptimal
section ReplayedModule64
open MeasureTheory Set Finset DoubleCorrRME TopologicalSpace
open scoped BigOperators ENNReal RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 2500000 in
/-- The clean sample has one large index subset whose mean and second moment
are simultaneously stable against all allowed subsequent removals. -/
theorem cg_robust_pooled_optimal :
    ∃ c : ℝ, 0 < c ∧ ∃ Cα : ℝ, 0 < Cα ∧ ∃ CΔ : ℝ, 0 < CΔ ∧
      ∀ (m d : ℕ), 1 ≤ m → ∀ (P : Measure (Vec d)) [IsProbabilityMeasure P], IsBoundedCovLaw P →
        ∀ q η : ℝ, 0 < q → q < 1 → 0 < η → η < c →
          let α' : ℝ := Cα * (η + Real.log (1 / q) / m)
          let Δ : ℝ := CΔ * (Real.sqrt ((∫ x, ‖x - popMean P‖ ^ 2 ∂P) / m) + Real.sqrt α' +
            Real.sqrt (Real.log (1 / q) / m))
          α' ≤ c →
          ∃ S : Set (Fin m → Vec d), MeasurableSet S ∧
            ENNReal.ofReal (1 - q) ≤ (Measure.pi fun _ : Fin m => P) S ∧
            ∀ Z ∈ S, ∃ I : Finset (Fin m), (1 - α') * (m : ℝ) ≤ I.card ∧
              IsStable Z I α' Δ (popMean P) 1 := by
  let C := cgRobustProbeRadius
  let p := cgRobustProbeMass
  have Cp : 0 < C := cg_robust_probe_radius_pos
  have pp : 0 < p := cg_robust_probe_mass_pos
  let D := 32 + 4*C^2/p + 16*C/p + 2/p
  have D32 : 32 ≤ D := by
    have a : 0 ≤ 4*C^2/p := by positivity
    have b : 0 ≤ 16*C/p := by positivity
    have c : 0 ≤ 2/p := by positivity
    dsimp [D]; linarith
  have D1 : 1 ≤ D := by linarith
  have c1 : 4*C^2/p ≤ D := by
    have b : 0 ≤ 16*C/p := by positivity
    have c : 0 ≤ 2/p := by positivity
    dsimp [D]; linarith
  have c2 : 16*C/p ≤ D := by
    have a : 0 ≤ 4*C^2/p := by positivity
    have c : 0 ≤ 2/p := by positivity
    dsimp [D]; linarith
  have c3 : 2/p ≤ D := by
    have a : 0 ≤ 4*C^2/p := by positivity
    have b : 0 ≤ 16*C/p := by positivity
    dsimp [D]; linarith
  let K := cgRobustTuneK D
  let L := cgRobustTuneC D
  obtain ⟨Kp,Lp⟩ := cg_robust_tuning_pos D D1
  refine ⟨1/4,by norm_num,K,Kp,L,Lp,?_⟩
  intro m d hm P _ hP q η qp qt ηp ηt α Δ αb
  have mn : 0 < m := hm
  let N := (m:ℝ)
  have Np : 0 < N := by dsimp [N]; exact_mod_cast mn
  let b := Real.log (1/q)
  let l := b/N
  let σ := ∫ x, ‖x-popMean P‖^2 ∂P
  let h := Real.sqrt (σ/N)
  let X := Real.sqrt α+h
  let R := K*X/α
  have b0 : 0 ≤ b := Real.log_nonneg ((le_div_iff₀ qp).mpr (by linarith))
  have l0 : 0 ≤ l := by dsimp [l]; positivity
  have σ0 : 0 ≤ σ := integral_nonneg (fun _ => sq_nonneg _)
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have ep : 0 < α := by change 0 < K*(η+l); positivity
  have es : α < 1/2 := by linarith
  have el : K*l ≤ α := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ηp.le) Kp.le
  have Rp : 0 < R := by unfold R X; positivity
  have W : Real.sqrt (N*σ) = N*h := by
    have a : N*σ = N^2*(σ/N) := by field_simp [Np.ne']
    rw [a,Real.sqrt_mul (sq_nonneg N),Real.sqrt_sq Np.le]
  have B : N*l = b := by dsimp [l]; field_simp [Np.ne']
  let Sc := 4*(N*C^2+4*R*C*(N*h))+2*R^2*b
  let St := 8*N/R+32*(N*h)+4*R*b
  have Sc0 : 0 ≤ Sc := by unfold Sc; positivity
  have St0 : 0 ≤ St := by unfold St; positivity
  obtain ⟨G,GM,GP,HG⟩ := cg_robust_joint_clipped_confidence R C Rp Cp P hP m mn q qp qt
  refine ⟨G,GM,GP,?_⟩
  intro z hz
  have M := HG z hz
  have Cb (u : Vec d) (hu : ‖u‖ ≤ C) :
      ∑ i : Fin m,min (R^2) ((inner ℝ u (z i-popMean P))^2) ≤ Sc := by
    have A := M.1 u hu
    change (∑ i : Fin m,cgClippedScore R u (popMean P) (z i)) ≤
      4*(N*C^2+4*R*C*Real.sqrt (N*σ))+2*R^2*b at A
    rw [W] at A
    simpa only [cgClippedScore,cgRobustClippedSq,min_comm] using A
  have Tb (u : Vec d) (hu : ‖u‖ = 1) :
      ∑ i : Fin m,cgRobustSignedClip R (inner ℝ u (z i-popMean P)) ≤ St := by
    have A := M.2 u hu.le
    change (∑ i : Fin m,cgSignedScore R u (popMean P) (z i)) ≤
      8*N/R+32*Real.sqrt (N*σ)+4*R*b at A
    rw [W] at A
    exact A
  obtain ⟨w, hw, loss, mean, cov⟩ := cg_robust_same_weights_from_clipped
    (fun i : Fin m => z i-popMean P) R Sc St Rp Sc0 St0 Cb Tb
  let BC := (Sc/p)/N
  let BT := St/N
  have BC0 : 0 ≤ BC := by unfold BC; positivity
  have BT0 : 0 ≤ BT := by unfold BT; positivity
  have BCeq : N*BC = Sc/p := by dsimp [BC]; field_simp [Np.ne']
  have BTeq : N*BT = St := by dsimp [BT]; field_simp [Np.ne']
  have BoundC : BC ≤ D*(1+R*h+R^2*l) := by
    have E : BC = (4*C^2/p)+(16*C/p)*(R*h)+(2/p)*(R^2*l) := by
      unfold BC Sc
      rw [← B]
      field_simp [Np.ne',pp.ne']
      <;> ring
    rw [E]
    have H₁ := mul_le_mul_of_nonneg_right c2 (show 0 ≤ R*h by positivity)
    have H₂ := mul_le_mul_of_nonneg_right c3 (show 0 ≤ R^2*l by positivity)
    nlinarith only [c1,H₁,H₂]
  have BoundT : BT ≤ D*(1/R+h+R*l) := by
    have E : BT = 8*(1/R)+32*h+4*(R*l) := by
      unfold BT St
      rw [← B]
      field_simp [Np.ne',Rp.ne']
      <;> ring
    rw [E]
    have H₁ := mul_le_mul_of_nonneg_right (show 8 ≤ D by linarith) (one_div_nonneg.mpr Rp.le)
    have H₂ := mul_le_mul_of_nonneg_right D32 h0
    have H₃ := mul_le_mul_of_nonneg_right (show 4 ≤ D by linarith) (show 0 ≤ R*l by positivity)
    nlinarith only [H₁,H₂,H₃]
  have Lw : ∑ i, (1-w i) ≤ (Fintype.card (Fin m):ℝ)*(2*BC/R^2) := by
    change _ ≤ 2*(Sc/p)/R^2 at loss
    simp only [Fintype.card_fin]
    change _ ≤ N*(2*BC/R^2)
    rwa [show N*(2*BC/R^2)=2*(N*BC)/R^2 by ring,BCeq]
  have Mw : ‖∑ i,w i • (z i-popMean P)‖ ≤
      (Fintype.card (Fin m):ℝ)*(BT+3*BC/R) := by
    change _ ≤ St+R*(2*(Sc/p)/R^2)+(Sc/p)/R at mean
    simp only [Fintype.card_fin]
    change _ ≤ N*(BT+3*BC/R)
    rw [show N*(BT+3*BC/R)=N*BT+3*(N*BC)/R by ring,BCeq,BTeq]
    convert mean using 1
    field_simp [Rp.ne']
    <;> ring
  have Vw : ∀ u : Vec d, ‖u‖=1 → ∑ i,w i*(inner ℝ u (z i-popMean P))^2 ≤
      (Fintype.card (Fin m):ℝ)*BC := by
    intro u hu
    simp only [Fintype.card_fin]
    change _ ≤ N*BC
    rw [BCeq]
    exact cov u hu.le
  letI : Nonempty (Fin m) := ⟨⟨0,mn⟩⟩
  obtain ⟨J,JL,JS⟩ := cg_robust_tuning z (popMean P) D α h l D1 ep es h0 l0 el
    BC BT BC0 BT0 w (fun i => (hw i).1) (fun i => (hw i).2) BoundC BoundT Lw Mw Vw
  refine ⟨J,by simpa only [Fintype.card_fin] using JL,?_⟩
  have LE : L*X ≤ Δ := by
    change L*(Real.sqrt α+h) ≤ L*(h+Real.sqrt α+Real.sqrt l)
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.sqrt_nonneg l]) Lp.le
  intro Y Yj Yn Yl
  have V := JS Y Yj Yn Yl
  have sq := pow_le_pow_left₀ (by dsimp [X]; positivity : 0 ≤ L*X) LE 2
  exact ⟨V.1.trans LE,V.2.trans (div_le_div_of_nonneg_right sq ep.le)⟩

end CondGeoVerif.Supplement
end ReplayedModule64

-- CGFollowupRobustDoubleCorr49
section ReplayedModule65
open Filter Set Finset
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Lemma 4.9 of Aliakbarpour, Liu and Yin, after splitting out the reusable
Gaussian majorant and convex trimming arguments. The proof does not depend
on the dimension or on knowing a particular robust mean estimator. -/
theorem cg_robust_doublecorr_49 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N d : ℕ), 1 ≤ N → ∀ (v : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ),
        (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          ((N : ℝ))⁻¹ * ∑ i, |inner ℝ u (v i)| ≤ ρ) →
        ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
          ∃ I : Finset (Fin N), (1 - γ) * (N : ℝ) ≤ I.card ∧
            ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
              ((I.card : ℝ))⁻¹ * ∑ i ∈ I, |inner ℝ u (v i)| ^ 2 ≤ C * (ρ ^ 2 / γ) := by
  classical
  let c := cgRobustNormalAbs
  have cp : 0 < c := cg_robust_normal_abs_pos
  refine ⟨2*(1/c)^2,by positivity,?_⟩
  intro N d Np v ρ given γ gp gh
  have P : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases unit : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1
  swap
  · push Not at unit
    exact ⟨Finset.univ,by simp [Fintype.card_fin]; nlinarith, fun u hu => (unit u hu).elim⟩
  obtain ⟨u0,h0⟩ := unit
  have R0 : 0 ≤ ρ := le_trans (by positivity) (given u0 h0)
  have bound (x : EuclideanSpace ℝ (Fin d)) : (∑ i,|inner ℝ x (v i)|) ≤
      ((N:ℝ)*ρ)*‖x‖ := by
    by_cases Z : x=0
    · simp [Z]
    let y := ‖x‖⁻¹ • x
    have Xp : 0 < ‖x‖ := norm_pos_iff.mpr Z
    have y1 : ‖y‖ = 1 := by
      rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr Xp.le),inv_mul_cancel₀ Xp.ne']
    have A := given y y1
    have e : (∑ i, |inner ℝ y (v i)|) = ‖x‖⁻¹*(∑ i,|inner ℝ x (v i)|) := by
      simp_rw [y,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr Xp.le), ← Finset.mul_sum]
    rw [e,← mul_assoc,← mul_inv] at A
    rw [← div_eq_inv_mul] at A
    have Q := (div_le_iff₀ (mul_pos P Xp)).mp A
    simpa [mul_assoc,mul_left_comm,mul_comm] using Q
  let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  let S := (N:ℝ)*ρ/c
  have DC : IsCompact D := isCompact_closedBall _ _
  have DN : D.Nonempty := ⟨0,by simp [D]⟩
  have cont : Continuous (cgRobustQuadratics v) := by
    apply continuous_pi
    intro i
    unfold cgRobustQuadratics
    fun_prop
  have cap (a : Fin N → ℝ) (ha : a ∈ convexHull ℝ (cgRobustQuadratics v '' D)) :
      (∑ i,Real.sqrt (a i)) ≤ S := cg_robust_sqrt_majorant v _ (by positivity) bound a ha
  obtain ⟨I,hi,hI⟩ := cg_robust_convex_trim D DN DC _ cont
    (fun u _ i => sq_nonneg _) S (by dsimp [S]; positivity) cap N P
    (by simp [Fintype.card_fin]) γ gp gh
  refine ⟨I,hi,fun u hu => ?_⟩
  have hD : u ∈ D := by simp [D,Metric.mem_closedBall,dist_zero_right,hu]
  have A := hI u hD
  have E : 2*(S/N)^2/γ = (2*(1/c)^2)*(ρ^2/γ) := by
    dsimp [S]; field_simp [P.ne',cp.ne',gp.ne'] <;> ring
  simpa only [cgRobustQuadratics,sq_abs,E] using A

end CondGeoVerif.Supplement
end ReplayedModule65

-- CGFollowupRobustStableBatches
section ReplayedModule66
open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- A deterministic bridge to the second stable reference in Lemma 4.1.
Uniform absolute projection control gives one common retained set whose
large subsets all satisfy both mean and spectral covariance bounds. -/
theorem cg_robust_stable_batches :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ), 1 ≤ N →
      ∀ (b : Fin N → Vec d) (μ : Vec d) (ρ : ℝ), 0 ≤ ρ →
        (∀ u : Vec d, ‖u‖ = 1 →
          (N : ℝ)⁻¹ * ∑ i, |inner ℝ u (b i - μ)| ≤ ρ) →
        ∀ γ Lshift : ℝ, 0 < γ → γ < 1 / 2 → |Lshift| ≤ ρ^2/γ →
          ∃ J : Finset (Fin N), (1-γ)*(N:ℝ) ≤ J.card ∧
            IsStable b J γ (C * ρ) μ (Lshift • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  classical
  obtain ⟨A,Ap,H⟩ := cg_robust_doublecorr_49
  let C := 5+2*A
  have C4 : 4 ≤ C := by dsimp [C]; linarith
  have Csq : 2*A+1 ≤ C^2 := by dsimp [C]; nlinarith [sq_nonneg A]
  refine ⟨C,by linarith,?_⟩
  intro N d Np b μ ρ ρ0 P γ Lshift gp gh Lshifth
  have N0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨J,cJ,L⟩ := H N d Np (fun i => b i - μ) ρ P γ gp gh
  refine ⟨J,cJ,?_⟩
  intro T hTJ ht cT
  have Tp : 0 < (T.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr ht)
  have J0 : 0 ≤ (J.card : ℝ) := by positivity
  have LeJ : (J.card : ℝ) ≤ 2*T.card := by
    nlinarith [mul_nonneg (show 0 ≤ 1-2*γ by linarith) J0]
  have LeN' : (N : ℝ) ≤ 2*J.card := by
    nlinarith [mul_nonneg (show 0 ≤ 1-2*γ by linarith) N0.le]
  have LeN : (N : ℝ) ≤ 4*T.card := by linarith
  have B0 : 0 ≤ A * (ρ^2/γ) := by positivity
  have b1 (u : Vec d) (hu : ‖u‖ = 1) :
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, |inner ℝ u (b i - μ)| ≤ 4*ρ := by
    have X := P u hu
    rw [inv_mul_eq_div,div_le_iff₀ N0] at X
    rw [inv_mul_eq_div,div_le_iff₀ Tp]
    calc
      _ ≤ ∑ i, |inner ℝ u (b i - μ)| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ ρ * (N:ℝ) := X
      _ ≤ ρ * (4*T.card) := mul_le_mul_of_nonneg_left LeN ρ0
      _ = _ := by ring
  have b2 (u : Vec d) (hu : ‖u‖ = 1) :
      (T.card : ℝ)⁻¹ * ∑ i ∈ T, (inner ℝ u (b i - μ))^2 ≤ 2*A*(ρ^2/γ) := by
    have Jp : 0 < (J.card : ℝ) := by linarith
    have X := L u hu
    simp only [sq_abs] at X
    rw [inv_mul_eq_div,div_le_iff₀ Jp] at X
    rw [inv_mul_eq_div,div_le_iff₀ Tp]
    calc
      _ ≤ ∑ i ∈ J, (inner ℝ u (b i - μ))^2 :=
        sum_le_sum_of_subset_of_nonneg hTJ (fun _ _ _ => sq_nonneg _)
      _ ≤ A*(ρ^2/γ) * J.card := X
      _ ≤ A*(ρ^2/γ) * (2*T.card) := mul_le_mul_of_nonneg_left LeJ B0
      _ = _ := by ring
  constructor
  · exact (cg_robust_meanOn_abs_test b T ht μ (4*ρ) (by positivity) b1).trans
      (mul_le_mul_of_nonneg_right C4 ρ0)
  · have Z := cg_robust_moment_op_le b T μ (2*A*(ρ^2/γ)) (by positivity) b2
    calc
      _ ≤ HighDimProb.QuadraticForms.opNorm (momentOn b T μ) + |Lshift| :=
        cg_robust_opNorm_sub_scalar_id _ _
      _ ≤ 2*A*(ρ^2/γ) + ρ^2/γ := add_le_add Z Lshifth
      _ = (2*A+1)*(ρ^2/γ) := by ring
      _ ≤ C^2*(ρ^2/γ) := mul_le_mul_of_nonneg_right Csq (by positivity)
      _ = _ := by ring

end CondGeoVerif.Supplement
end ReplayedModule66

-- CGFollowupRobustRecovered47
section ReplayedModule67
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustPermAverage {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ * ∑ p, f p

theorem cg_robust_perm_precomposition {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) (a : Equiv.Perm X) :
    cgRobustPermAverage (fun p => f (a.trans p)) = cgRobustPermAverage f := by
  let e : Equiv.Perm X ≃ Equiv.Perm X :=
    ⟨fun p => a.trans p,fun p => a.symm.trans p,
      fun p => by ext x; simp, fun p => by ext x; simp⟩
  unfold cgRobustPermAverage
  rw [← e.sum_comp f]
  rfl

theorem cg_robust_perm_one_pos {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (i j : X) :
    cgRobustPermAverage (fun p => f (p i)) = cgRobustPermAverage (fun p => f (p j)) := by
  simpa [Equiv.trans_apply] using
    (cg_robust_perm_precomposition (fun p => f (p i)) (Equiv.swap i j)).symm

theorem cg_robust_perm_pair_transport {X : Type*} [DecidableEq X]
    (i j k l : X) (ij : i ≠ j) (kl : k ≠ l) :
    ∃ a : Equiv.Perm X, a i=k ∧ a j=l := by
  let A := Equiv.swap i k
  let B := Equiv.swap (A j) l
  have K : A i=k := by simp [A]
  have N : k ≠ A j := fun h => ij (A.injective (K.trans h))
  refine ⟨A.trans B,?_ ,?_⟩
  · simp [Equiv.trans_apply,K,B,Equiv.swap_apply_of_ne_of_ne N kl]
  · simp [Equiv.trans_apply,B]

theorem cg_robust_perm_two_pos {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → X → ℝ) (i j k l : X) (ij : i ≠ j) (kl : k ≠ l) :
    cgRobustPermAverage (fun p => f (p i) (p j)) =
      cgRobustPermAverage (fun p => f (p k) (p l)) := by
  obtain ⟨a,A,B⟩ := cg_robust_perm_pair_transport i j k l ij kl
  simpa [Equiv.trans_apply,A,B] using
    (cg_robust_perm_precomposition (fun p => f (p i) (p j)) a).symm

/-- Single-coordinate marginals of a uniformly random permutation are
uniform, including when its observations are not independent. -/
theorem cg_robust_perm_uniform_one {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → ℝ) (i : X) :
    cgRobustPermAverage (fun p => f (p i)) = (Fintype.card X : ℝ)⁻¹ * ∑ j,f j := by
  have P : (0:ℝ) < Fintype.card X := by
    letI : Nonempty X := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have Q : (0:ℝ) < Fintype.card (Equiv.Perm X) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl X⟩)
  have K : (∑ j : X, cgRobustPermAverage (fun p => f (p j))) = ∑ j,f j := by
    unfold cgRobustPermAverage
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [Equiv.sum_comp]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ Q.ne',one_mul]
  simp_rw [cg_robust_perm_one_pos f _ i] at K
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at K
  rw [← K,← mul_assoc,inv_mul_cancel₀ P.ne',one_mul]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_perm_uniform_pair {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → X → ℝ) (i j : X) (ij : i ≠ j) :
    cgRobustPermAverage (fun p => f (p i) (p j)) =
      (((Finset.univ : Finset X).offDiag).card : ℝ)⁻¹ *
        ∑ x ∈ (Finset.univ : Finset X).offDiag, f x.1 x.2 := by
  classical
  let O := (Finset.univ : Finset X).offDiag
  have OM : ∀ x : X×X, x ∈ O ↔ x.1 ≠ x.2 := by intro x; simp [O,Finset.mem_offDiag]
  have ON : O.Nonempty := ⟨(i,j),(OM _).mpr ij⟩
  have P : (0 : ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr ON
  have Q : (0:ℝ) < Fintype.card (Equiv.Perm X) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl X⟩)
  have rearrange (p : Equiv.Perm X) :
      ∑ x ∈ O, f (p x.1) (p x.2) = ∑ x ∈ O, f x.1 x.2 := by
    apply Finset.sum_bij (fun x _ => (p x.1,p x.2))
    · intro x hx
      exact (OM _).mpr (fun e => (OM _).mp hx (p.injective e))
    · intro a _ b _ E
      exact Prod.ext (p.injective (congrArg Prod.fst E)) (p.injective (congrArg Prod.snd E))
    · intro b hb
      exact ⟨(p.symm b.1,p.symm b.2),(OM _).mpr (fun e => (OM _).mp hb (p.symm.injective e)),
        by simp⟩
    · simp
  have K : (∑ x ∈ O,cgRobustPermAverage (fun p => f (p x.1) (p x.2))) = ∑ x ∈ O,f x.1 x.2 := by
    unfold cgRobustPermAverage
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [rearrange]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ Q.ne',one_mul]
  have H : (∑ x ∈ O,cgRobustPermAverage (fun p => f (p x.1) (p x.2))) =
      ∑ x ∈ O,cgRobustPermAverage (fun p => f (p i) (p j)) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact cg_robust_perm_two_pos f _ _ _ _ ((OM _).mp hx) ij
  rw [H,Finset.sum_const,nsmul_eq_mul] at K
  change _ = (O.card : ℝ)⁻¹ * _
  rw [← K,← mul_assoc,inv_mul_cancel₀ P.ne',one_mul]

/-- Separate the ordered cross terms in the square of a finite sum. -/
theorem cg_robust_sum_sq_offdiag {X : Type*} [DecidableEq X]
    (F : Finset X) (v : X→ℝ) :
    (∑ i ∈ F, v i)^2 = (∑ i ∈ F, (v i)^2) + ∑ p ∈ F.offDiag, v p.1*v p.2 := by
  have E : (∑ i ∈ F, v i)^2 = ∑ p ∈ F ×ˢ F, v p.1*v p.2 := by
    rw [pow_two, Finset.sum_mul, Finset.sum_product]
    simp only [Finset.mul_sum]
  rw [E,← Finset.diag_union_offDiag,Finset.sum_union (Finset.disjoint_diag_offDiag F)]
  congr 1
  unfold Finset.diag
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_two]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_perm_avg_add {X : Type*} [Fintype X] [DecidableEq X]
    (f g : Equiv.Perm X → ℝ) :
    cgRobustPermAverage (fun p => f p + g p) =
      cgRobustPermAverage f + cgRobustPermAverage g := by
  simp [cgRobustPermAverage,Finset.sum_add_distrib,mul_add]

theorem cg_robust_perm_avg_sum {X I : Type*} [Fintype X] [DecidableEq X]
    (F : Finset I) (f : Equiv.Perm X → I → ℝ) :
    cgRobustPermAverage (fun p => ∑ i ∈ F,f p i) = ∑ i ∈ F,cgRobustPermAverage (fun p => f p i) := by
  unfold cgRobustPermAverage
  rw [← Finset.mul_sum,Finset.sum_comm]

theorem cg_robust_perm_cross_negative {X : Type*} [Fintype X] [DecidableEq X]
    (x : X → ℝ) (zero : ∑ i,x i = 0) (i j : X) (ij : i ≠ j) :
    cgRobustPermAverage (fun p => x (p i)*x (p j)) ≤ 0 := by
  rw [cg_robust_perm_uniform_pair (fun a b => x a*x b) i j ij]
  have H := cg_robust_sum_sq_offdiag (Finset.univ : Finset X) x
  rw [zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at H
  have P : 0 ≤ ∑ j,x j^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  linarith

/-- A fixed-size group of permuted entries is sampled without replacement.
Its centered sum has no larger second moment than the same number of
independent draws with replacement. -/
theorem cg_robust_perm_group_sq_le {X : Type*} [Fintype X] [DecidableEq X]
    (x : X → ℝ) (zero : ∑ i,x i = 0) (R : Finset X) :
    cgRobustPermAverage (fun p => (∑ i ∈ R,x (p i))^2) ≤
      (R.card : ℝ) * ((Fintype.card X : ℝ)⁻¹ * ∑ i,x i^2) := by
  simp_rw [cg_robust_sum_sq_offdiag]
  rw [cg_robust_perm_avg_add,cg_robust_perm_avg_sum,cg_robust_perm_avg_sum]
  simp_rw [cg_robust_perm_uniform_one (fun j => x j^2)]
  rw [Finset.sum_const,nsmul_eq_mul]
  have B : (∑ i ∈ R.offDiag, cgRobustPermAverage (fun p => x (p i.1)*x (p i.2))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    exact cg_robust_perm_cross_negative x zero i.1 i.2 (Finset.mem_offDiag.mp hi).2.2
  linarith

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_perm_avg_mono {X : Type*} [Fintype X] [DecidableEq X]
    (f g : Equiv.Perm X → ℝ) (H : ∀ p,f p≤g p) :
    cgRobustPermAverage f ≤ cgRobustPermAverage g := by
  unfold cgRobustPermAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => H p)) (by positivity)

theorem cg_robust_perm_avg_const_mul {X : Type*} [Fintype X] [DecidableEq X]
    (f : Equiv.Perm X → ℝ) (r : ℝ) :
    cgRobustPermAverage (fun p => r*f p) = r*cgRobustPermAverage f := by
  simp [cgRobustPermAverage,← Finset.mul_sum,mul_left_comm]

theorem cg_robust_batch_projection_second {N n d : ℕ} (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (center : ∑ k,v k=0)
    (cov : (1 / ((N:ℝ)*n)) * ∑ k,(inner ℝ h (v k))^2 ≤ ‖h‖^2)
    (i : Fin N) :
    permAvg (N*n) (fun p => (inner ℝ h (batchMean v p i))^2) ≤  ‖h‖^2 / (n:ℝ) := by
  let e : Fin n ↪ Fin (N*n) := ⟨fun j => finProdFinEquiv (i,j),by
    intro a b E; exact congrArg Prod.snd (finProdFinEquiv.injective E)⟩
  let F : Finset (Fin (N*n)) := Finset.univ.map e
  let x (k : Fin (N*n)) := inner ℝ h (v k)
  have xc : ∑ k,x k=0 := by
    change ∑ k,inner ℝ h (v k)=0
    rw [← inner_sum,center,inner_zero_right]
  have En (p : Equiv.Perm (Fin (N*n))) :
      inner ℝ h (batchMean v p i) = (n:ℝ)⁻¹*(∑ k ∈ F,x (p k)) := by
    unfold batchMean
    rw [real_inner_smul_right,inner_sum]
    rw [show F = Finset.univ.map e from rfl,Finset.sum_map] <;> rfl
  have Ec : F.card=n := by simp [F,Finset.card_map,Fintype.card_fin]
  have B := (cg_robust_perm_group_sq_le x xc F)
  have eq : (permAvg (N*n) (fun p => (inner ℝ h (batchMean v p i))^2)) =
      (n:ℝ)⁻¹^2 * cgRobustPermAverage (fun p => (∑ k ∈ F,x (p k))^2) := by
    simp_rw [En,mul_pow]
    change cgRobustPermAverage _ = _
    rw [cg_robust_perm_avg_const_mul]
  rw [eq]
  calc
    _ ≤ (n:ℝ)⁻¹^2 * ((n:ℝ)*((Fintype.card (Fin (N*n)) : ℝ)⁻¹*(∑ k,x k^2))) :=
      mul_le_mul_of_nonneg_left (by simpa only [Ec] using B) (sq_nonneg _)
    _ = (n:ℝ)⁻¹ * ((1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2)) := by
      simp only [Fintype.card_fin,Nat.cast_mul, one_div,x]
      have positive : (0:ℝ) < n := by exact_mod_cast np
      field_simp [positive.ne'] <;> ring
    _ ≤ (n:ℝ)⁻¹ * ‖h‖^2 :=
      mul_le_mul_of_nonneg_left cov (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [div_eq_inv_mul]

theorem cg_robust_batch_G_second {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (center : ∑ k,v k=0)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2) :
    permAvg (N*n) (fun p => (gH v h p)^2) ≤ ‖h‖^2 / (n:ℝ) := by
  have P : (0:ℝ) < N := by exact_mod_cast Np
  let f (p : Equiv.Perm (Fin (N*n))) (i : Fin N) := inner ℝ h (batchMean v p i)
  have point (p : Equiv.Perm (Fin (N*n))) :
      (gH v h p)^2 ≤ (N:ℝ)⁻¹*(∑ i,f p i^2) := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun i => |f p i|) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at H
    unfold gH
    change ((N:ℝ)⁻¹*(∑ i,|f p i|))^2 ≤ _
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left H (sq_nonneg ((N:ℝ)⁻¹))).trans_eq
    field_simp [P.ne'] <;> ring
  change cgRobustPermAverage _ ≤ _
  apply (cg_robust_perm_avg_mono _ _ point).trans
  rw [cg_robust_perm_avg_const_mul,cg_robust_perm_avg_sum]
  calc
    _ ≤ (N:ℝ)⁻¹ * (∑ _ : Fin N, ‖h‖^2/(n:ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
        cg_robust_batch_projection_second np v h center cov i)) (by positivity)
    _ = _ := by simp [nsmul_eq_mul,Fintype.card_fin,← mul_assoc,inv_mul_cancel₀ P.ne']

/-- The p = 2 case of the registered fixed-direction concentration claim,
with the leading constant one and no need for its extra sqrt(2/(N n)) term. -/
theorem cg_robust_batch_G_L2 {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (center : ∑ k,v k=0)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2) :
    permLp (N*n) 2 (gH v h) ≤ ‖h‖ / Real.sqrt n := by
  unfold permLp
  simp_rw [Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow]
  have H := Real.sqrt_le_sqrt (cg_robust_batch_G_second Np np v h center cov)
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg h)] at H
  exact H

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_batch_L1_sensitivity {N n d : ℕ}
    (v : Fin (N*n) → DoubleCorrRME.Vec d) (h : DoubleCorrRME.Vec d)
    (p q : Equiv.Perm (Fin (N*n))) :
    |gH v h p - gH v h q| ≤ (((N:ℝ)*n)⁻¹) *
      ∑ k, |inner ℝ h (v (p k)) - inner ℝ h (v (q k))| := by
  let x k := inner ℝ h (v k)
  let a (i : Fin N) (j : Fin n) := finProdFinEquiv (i,j)
  have f (i : Fin N) (π : Equiv.Perm (Fin (N*n))) :
      inner ℝ h (batchMean v π i) = (n:ℝ)⁻¹ * ∑ j,x (π (a i j)) := by
    unfold batchMean
    rw [real_inner_smul_right,inner_sum]
  have B (i : Fin N) :
      abs (|inner ℝ h (batchMean v p i)| - |inner ℝ h (batchMean v q i)|) ≤
        (n:ℝ)⁻¹ * ∑ j, |x (p (a i j))-x (q (a i j))| := by
    apply (abs_abs_sub_abs_le_abs_sub _ _).trans
    rw [f,f,← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  unfold gH
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have H : abs (∑ i : Fin N, (|inner ℝ h (batchMean v p i)| - |inner ℝ h (batchMean v q i)|)) ≤
      ∑ i : Fin N, (n:ℝ)⁻¹ * ∑ j, |x (p (a i j))-x (q (a i j))| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => B i))
  apply (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
  rw [← Finset.mul_sum,← Finset.sum_product']
  change (N:ℝ)⁻¹ * ((n:ℝ)⁻¹*∑ z : Fin N×Fin n,
        |x (p (finProdFinEquiv z))-x (q (finProdFinEquiv z))|) = _
  rw [show (∑ z : Fin N×Fin n,|x (p (finProdFinEquiv z))-x (q (finProdFinEquiv z))|) =
      ∑ k,|x (p k)-x (q k)| from finProdFinEquiv.sum_comp (fun k => |x (p k)-x (q k)|)]
  rw [mul_inv]
  ring

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_swap_L1 {X : Type*} [Fintype X] [DecidableEq X]
    (x : X → ℝ) (i j : X) :
    (∑ k,|x k-x (Equiv.swap i j k)|) = 2*|x i-x j| := by
  by_cases E : i=j
  · subst j
    simp
  let f (k : X) := |x k-x (Equiv.swap i j k)|
  have Z (k : X) (hi : k≠i) (hj : k≠j) : f k=0 := by
    simp [f,Equiv.swap_apply_of_ne_of_ne hi hj]
  have first := Finset.sum_erase_add (Finset.univ : Finset X) f (Finset.mem_univ i)
  have last := Finset.sum_erase_add ((Finset.univ : Finset X).erase i) f
    (Finset.mem_erase.mpr ⟨Ne.symm E,Finset.mem_univ j⟩)
  have rest : (∑ k ∈ ((Finset.univ : Finset X).erase i).erase j,f k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact Z k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
  change (∑ k,f k)=_
  rw [← first,← last,rest,zero_add]
  simp [f,abs_sub_comm (x j) (x i),two_mul]

theorem cg_robust_batch_swap_bound {N n d : ℕ}
    (v : Fin (N*n) → Vec d) (h : Vec d) (p : Equiv.Perm (Fin (N*n))) (i j : Fin (N*n)) :
    |gH v h p - gH v h ((Equiv.swap i j).trans p)| ≤
      (((N:ℝ)*n)⁻¹) * (2*|inner ℝ h (v (p i))-inner ℝ h (v (p j))|) := by
  have H := cg_robust_batch_L1_sensitivity v h p ((Equiv.swap i j).trans p)
  simpa only [Equiv.trans_apply,cg_robust_swap_L1 (fun k => inner ℝ h (v (p k))) i j] using H

theorem cg_robust_sq_differences {X : Type*} [Fintype X] (x : X → ℝ) :
    (∑ i,∑ j,(x i-x j)^2) =
      2*(Fintype.card X:ℝ)*(∑ i,x i^2)-2*(∑ i,x i)^2 := by
  have E (i j : X) : (x i-x j)^2=x i^2+x j^2-2*x i*x j := by ring
  simp_rw [E,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,← Finset.mul_sum,← Finset.sum_mul]
  rw [← Finset.mul_sum (s:=Finset.univ) (f:=x) (a:=(2:ℝ))]
  ring

set_option maxHeartbeats 1300000 in
/-- Uniform deterministic energy bound for the batch statistic, summing over
all ordered transpositions. Diagonal transpositions contribute zero. -/
theorem cg_robust_batch_swap_gradient {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2)
    (p : Equiv.Perm (Fin (N*n))) :
    (∑ i,∑ j,(gH v h p - gH v h ((Equiv.swap i j).trans p))^2) ≤ 8*‖h‖^2 := by
  let x k := inner ℝ h (v (p k))
  let m := (N:ℝ)*n
  have mp : 0 < m := mul_pos (by exact_mod_cast Np) (by exact_mod_cast np)
  have M : (Fintype.card (Fin (N*n)) : ℝ) = m := by simp [m]
  have C : (∑ k,x k^2) ≤ m*‖h‖^2 := by
    have H := cov
    change 1/m * (∑ k,(inner ℝ h (v k))^2) ≤ _ at H
    rw [one_div, ← div_eq_inv_mul] at H
    exact (Equiv.sum_comp p (fun k => (inner ℝ h (v k))^2)).trans_le
      (by simpa [mul_comm] using (div_le_iff₀ mp).mp H)
  have sq (i j : Fin (N*n)) :
      (gH v h p-gH v h ((Equiv.swap i j).trans p))^2 ≤
        (4*m⁻¹^2)*(x i-x j)^2 := by
    have H := cg_robust_batch_swap_bound v h p i j
    change |gH v h p-gH v h ((Equiv.swap i j).trans p)| ≤ m⁻¹ * (2*|x i-x j|) at H
    have E := pow_le_pow_left₀ (abs_nonneg _) H 2
    simpa only [mul_pow,sq_abs, show (2:ℝ)^2=4 by norm_num,mul_left_comm,mul_comm,mul_assoc] using E
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => sq i j))).trans
  simp_rw [← Finset.mul_sum]
  rw [cg_robust_sq_differences,M]
  have B : 2*m*(∑ i,x i^2)-2*(∑ i,x i)^2 ≤ 2*m*(m*‖h‖^2) := by
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left C (by positivity))
  apply (mul_le_mul_of_nonneg_left B (by positivity)).trans_eq
  field_simp [mp.ne'] <;> ring

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

/-- Finite log-sum inequality for positive masses. -/
theorem cg_robust_log_sum {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (∑ i, a i) * Real.log ((∑ i, a i) / (∑ i, b i)) ≤
      ∑ i, a i * Real.log (a i / b i) := by
  let A := ∑ i, a i
  let B := ∑ i, b i
  have P : 0 < A := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have Q : 0 < B := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have one (i : I) : a i * (Real.log (A/B) - Real.log (a i/b i)) ≤ (A/B)*b i-a i := by
    have X : 0 < (A/B)/(a i/b i) := div_pos (div_pos P Q) (div_pos (ha i) (hb i))
    have L := Real.log_le_sub_one_of_pos X
    rw [Real.log_div (div_ne_zero P.ne' Q.ne') (div_ne_zero (ha i).ne' (hb i).ne')] at L
    have J := mul_le_mul_of_nonneg_left L (ha i).le
    refine J.trans_eq ?_
    field_simp [P.ne',Q.ne',(ha i).ne',(hb i).ne'] <;> ring
  have S := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one i)
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at S
  change A * Real.log (A/B) - (∑ i,a i * Real.log (a i/b i)) ≤ A/B*B-A at S
  rw [div_mul_cancel₀ _ Q.ne',sub_self] at S
  exact sub_nonpos.mp S

noncomputable def cgRobustEntropyPair (a b : ℝ) :=
  (a-b)*(Real.log a-Real.log b)

theorem cg_robust_entropy_pair_log_sum {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    cgRobustEntropyPair (∑ i,a i) (∑ i,b i) ≤ ∑ i,cgRobustEntropyPair (a i) (b i) := by
  have P : 0 < ∑ i,a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have Q : 0 < ∑ i,b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have E (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      cgRobustEntropyPair a b = a*Real.log (a/b) + b*Real.log (b/a) := by
    rw [cgRobustEntropyPair,Real.log_div ha.ne' hb.ne',Real.log_div hb.ne' ha.ne']
    ring
  rw [E _ _ P Q]
  simp_rw [E _ _ (ha _) (hb _),Finset.sum_add_distrib]
  exact add_le_add (cg_robust_log_sum a b ha hb) (cg_robust_log_sum b a hb ha)

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustAvg {X : Type*} [Fintype X] (g : X → ℝ) :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x,g x

noncomputable def cgRobustEntropy {X : Type*} [Fintype X] (g : X → ℝ) :=
  cgRobustAvg (fun x => g x * Real.log (g x)) - cgRobustAvg g * Real.log (cgRobustAvg g)

theorem cg_robust_avg_pos {X : Type*} [Fintype X] [Nonempty X]
    (g : X → ℝ) (H : ∀ i, 0 < g i) : 0 < cgRobustAvg g := by
  unfold cgRobustAvg
  have P : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr P) (Finset.sum_pos (fun i _ => H i) Finset.univ_nonempty)

theorem cg_robust_avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    cgRobustAvg (fun i => f i - g i) = cgRobustAvg f - cgRobustAvg g := by
  simp only [cgRobustAvg,Finset.sum_sub_distrib,mul_sub]

theorem cg_robust_avg_mul_const {X : Type*} [Fintype X] (f : X → ℝ) (r : ℝ) :
    cgRobustAvg (fun i => f i*r) = cgRobustAvg f*r := by
  simp [cgRobustAvg,← Finset.sum_mul,mul_assoc]

theorem cg_robust_avg_const_mul {X : Type*} [Fintype X] (f : X → ℝ) (r : ℝ) :
    cgRobustAvg (fun i => r*f i) = r*cgRobustAvg f := by
  simp [cgRobustAvg,← Finset.mul_sum,mul_left_comm]

theorem cg_robust_avg_mono {X : Type*} [Fintype X] {f g : X → ℝ}
    (H : ∀ i,f i≤g i) : cgRobustAvg f≤cgRobustAvg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => H i)) (by positivity)

theorem cg_robust_avg_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) : cgRobustAvg (fun i => f (e i)) = cgRobustAvg f := by
  unfold cgRobustAvg
  rw [Fintype.card_congr e, e.sum_comp f]

theorem cg_robust_avg_product {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X×Y → ℝ) :
    cgRobustAvg f = cgRobustAvg (fun i : X => cgRobustAvg (fun j : Y => f (i,j))) := by
  unfold cgRobustAvg
  rw [Fintype.card_prod,Nat.cast_mul,mul_inv,← Finset.mul_sum,← Finset.sum_product',Finset.univ_product_univ]
  ring

/-- Decomposition of finite entropy into the entropy of fiber means and
the mean of the entropies within the fibers of a product. -/
theorem cg_robust_entropy_product {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X×Y → ℝ) :
    cgRobustEntropy f =
      cgRobustEntropy (fun i : X => cgRobustAvg (fun j : Y => f (i,j))) +
      cgRobustAvg (fun i : X => cgRobustEntropy (fun j : Y => f (i,j))) := by
  simp only [cgRobustEntropy,cg_robust_avg_sub]
  rw [cg_robust_avg_product (fun x => f x * Real.log (f x)), cg_robust_avg_product f]
  ring

theorem cg_robust_avg_log_le {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (H : ∀ i,0 < f i) :
    cgRobustAvg (fun i => Real.log (f i)) ≤ Real.log (cgRobustAvg f) := by
  let m := (Fintype.card X : ℝ)
  let A := ∑ i,f i
  have P : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have Q : 0 < A := Finset.sum_pos (fun i _ => H i) Finset.univ_nonempty
  have L := cg_robust_log_sum (fun _ : X => 1) f (fun _ => zero_lt_one) H
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,one_mul] at L
  simp_rw [Real.log_div one_ne_zero (H _).ne',Real.log_one,zero_sub,Finset.sum_neg_distrib] at L
  change m*Real.log (m/A) ≤ -(∑ i,Real.log (f i)) at L
  rw [Real.log_div P.ne' Q.ne'] at L
  change m⁻¹*(∑ i, Real.log (f i)) ≤ Real.log (m⁻¹*A)
  rw [← div_eq_inv_mul,div_le_iff₀ P,← div_eq_inv_mul,Real.log_div Q.ne' P.ne']
  linarith

/-- The entropy of positive masses is bounded by the average entropy pair
over all ordered pairs in the same finite set. -/
theorem cg_robust_entropy_complete {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (H : ∀ i,0 < f i) :
    cgRobustEntropy f ≤ (1/2:ℝ) *
      cgRobustAvg (fun z : X×X => cgRobustEntropyPair (f z.1) (f z.2)) := by
  let A := cgRobustAvg f
  let L := cgRobustAvg (fun i => Real.log (f i))
  let T := cgRobustAvg (fun i => f i * Real.log (f i))
  have C : 0 < A := cg_robust_avg_pos f H
  have E : cgRobustAvg (fun z : X×X => cgRobustEntropyPair (f z.1) (f z.2)) = 2*(T-A*L) := by
    have card_ne : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X).ne'
    have cn (r : ℝ) : cgRobustAvg (fun _ : X => r) = r := by
      simp only [cgRobustAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ card_ne,one_mul]
    rw [cg_robust_avg_product]
    have F (i j : X) : cgRobustEntropyPair (f i) (f j) =
        f i*Real.log (f i)-f i*Real.log (f j)-(f j*Real.log (f i)-f j*Real.log (f j)) := by
      unfold cgRobustEntropyPair
      ring
    simp_rw [F,cg_robust_avg_sub,cn,cg_robust_avg_const_mul,cg_robust_avg_mul_const]
    rw [cg_robust_avg_const_mul (fun i : X => Real.log (f i)) (cgRobustAvg f)]
    change T-A*L-(A*L-T) = _
    ring
  rw [E]
  have B := mul_le_mul_of_nonneg_left (cg_robust_avg_log_le f H) C.le
  change T-A*Real.log A ≤ (1/2:ℝ)*(2*(T-A*L))
  linarith

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

abbrev cgRobustExcept {X : Type*} (i : X) := { j : X // j ≠ i }

def cgRobustFixPerm {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) : Equiv.Perm X := Equiv.Perm.ofSubtype p

@[simp] theorem cg_robust_fix_perm_apply {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) : cgRobustFixPerm i p i = i := by
  exact Equiv.Perm.ofSubtype_apply_of_not_mem p (by simp)

theorem cg_robust_fix_perm_other {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) (j : cgRobustExcept i) :
    cgRobustFixPerm i p j = p j := by
  exact Equiv.Perm.ofSubtype_apply_of_mem p j.property

noncomputable def cgRobustRestrict {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm X) (hi : p i = i) : Equiv.Perm (cgRobustExcept i) :=
  p.subtypePerm (fun j => ⟨fun H eq => H (eq ▸ hi), fun H eq => H (p.injective (eq.trans hi.symm))⟩)

theorem cg_robust_fix_restrict {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm X) (hi : p i=i) :
    cgRobustFixPerm i (cgRobustRestrict i p hi) = p := by
  ext j
  by_cases E : j=i
  · subst j; simp [hi]
  · have H := cg_robust_fix_perm_other i (cgRobustRestrict i p hi) ⟨j,E⟩
    exact H

theorem cg_robust_restrict_fix {X : Type*} [DecidableEq X] (i : X)
    (p : Equiv.Perm (cgRobustExcept i)) (hi : cgRobustFixPerm i p i = i) :
    cgRobustRestrict i (cgRobustFixPerm i p) hi = p := by
  ext j
  exact cg_robust_fix_perm_other i p j

def cgRobustPermFiber {X : Type*} [DecidableEq X] (i y : X)
    (q : Equiv.Perm (cgRobustExcept i)) : Equiv.Perm X :=
  (cgRobustFixPerm i q).trans (Equiv.swap i y)

@[simp] theorem cg_robust_perm_fiber_apply {X : Type*} [DecidableEq X] (i y : X)
    (q : Equiv.Perm (cgRobustExcept i)) : cgRobustPermFiber i y q i = y := by
  simp [cgRobustPermFiber]

/-- Every permutation splits into its value at one fixed position and a
permutation of the complement. All fibers are exactly uniform. -/
noncomputable def cgRobustPermSplit {X : Type*} [DecidableEq X] (i : X) :
    (X × Equiv.Perm (cgRobustExcept i)) ≃ Equiv.Perm X where
  toFun p := cgRobustPermFiber i p.1 p.2
  invFun p := ⟨p i, cgRobustRestrict i (p.trans (Equiv.swap i (p i))) (by simp)⟩
  left_inv p := by
    obtain ⟨y,q⟩ := p
    have H : (cgRobustPermFiber i y q).trans (Equiv.swap i y) = cgRobustFixPerm i q := by
      ext k
      simp [cgRobustPermFiber]
    apply Prod.ext
    · simp
    · simp only [cg_robust_perm_fiber_apply]
      apply Equiv.ext
      intro j
      apply Subtype.ext
      change ((cgRobustPermFiber i y q).trans (Equiv.swap i y)) j = q j
      rw [H,cg_robust_fix_perm_other]
  right_inv p := by
    simp only [cgRobustPermFiber]
    rw [cg_robust_fix_restrict]
    ext k
    simp

theorem cg_robust_avg_perm_fibers {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (f : Equiv.Perm X → ℝ) :
    cgRobustAvg f = cgRobustAvg (fun y : X => cgRobustAvg (fun q => f (cgRobustPermFiber i y q))) := by
  rw [← cg_robust_avg_equiv (cgRobustPermSplit i) f, cg_robust_avg_product]
  rfl

theorem cg_robust_entropy_perm_fibers {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (f : Equiv.Perm X → ℝ) :
    cgRobustEntropy f =
      cgRobustEntropy (fun y : X => cgRobustAvg (fun q => f (cgRobustPermFiber i y q))) +
      cgRobustAvg (fun y : X => cgRobustEntropy (fun q => f (cgRobustPermFiber i y q))) := by
  have E (e : X × Equiv.Perm (cgRobustExcept i) ≃ Equiv.Perm X) :
      cgRobustEntropy (fun z => f (e z)) = cgRobustEntropy f := by
    unfold cgRobustEntropy
    rw [cg_robust_avg_equiv e (fun x => f x * Real.log (f x)), cg_robust_avg_equiv e f]
  rw [← E (cgRobustPermSplit i)]
  exact cg_robust_entropy_product (fun p => f ((cgRobustPermSplit i) p))

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_entropy_pair_homogeneous (t a b : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    cgRobustEntropyPair (t*a) (t*b) = t*cgRobustEntropyPair a b := by
  unfold cgRobustEntropyPair
  rw [Real.log_mul ht.ne' ha.ne',Real.log_mul ht.ne' hb.ne']
  ring

theorem cg_robust_entropy_pair_avg {X : Type*} [Fintype X] [Nonempty X]
    (f g : X → ℝ) (P : ∀ i,0 < f i) (Q : ∀ i,0 < g i) :
    cgRobustEntropyPair (cgRobustAvg f) (cgRobustAvg g) ≤
      cgRobustAvg (fun i => cgRobustEntropyPair (f i) (g i)) := by
  have C : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold cgRobustAvg
  rw [cg_robust_entropy_pair_homogeneous _ _ _ (inv_pos.mpr C)
    (Finset.sum_pos (fun i _ => P i) Finset.univ_nonempty)
    (Finset.sum_pos (fun i _ => Q i) Finset.univ_nonempty)]
  exact mul_le_mul_of_nonneg_left (cg_robust_entropy_pair_log_sum f g P Q) (inv_pos.mpr C).le

noncomputable def cgRobustFiberEquiv {X : Type*} [DecidableEq X] (i y : X) :
    Equiv.Perm (cgRobustExcept i) ≃ {p : Equiv.Perm X // p i=y} where
  toFun p := ⟨cgRobustPermFiber i y p,by simp⟩
  invFun p := ((cgRobustPermSplit i).symm p.val).2
  left_inv p := congrArg Prod.snd ((cgRobustPermSplit i).symm_apply_apply (y,p))
  right_inv p := by
    apply Subtype.ext
    have H := (cgRobustPermSplit i).apply_symm_apply p.val
    have Y : ((cgRobustPermSplit i).symm p.val).1=y := p.property
    change cgRobustPermFiber i y ((cgRobustPermSplit i).symm p.val).2 = p.val
    exact (congrArg (fun a => cgRobustPermFiber i a ((cgRobustPermSplit i).symm p.val).2) Y.symm).trans H

def cgRobustRelabelFiber {X : Type*} [DecidableEq X] (i y z : X) :
    {p : Equiv.Perm X // p i=y} ≃ {p : Equiv.Perm X // p i=z} where
  toFun p := ⟨p.val.trans (Equiv.swap y z),by simp [p.property]⟩
  invFun p := ⟨p.val.trans (Equiv.swap y z),by simp [p.property]⟩
  left_inv p := by ext j; simp
  right_inv p := by ext j; simp

noncomputable def cgRobustCouple {X : Type*} [DecidableEq X] (i y z : X) :
    Equiv.Perm (cgRobustExcept i) ≃ Equiv.Perm (cgRobustExcept i) :=
  (cgRobustFiberEquiv i y).trans ((cgRobustRelabelFiber i y z).trans (cgRobustFiberEquiv i z).symm)

theorem cg_robust_couple_action {X : Type*} [DecidableEq X] (i y z : X)
    (q : Equiv.Perm (cgRobustExcept i)) :
    cgRobustPermFiber i z (cgRobustCouple i y z q) =
      (cgRobustPermFiber i y q).trans (Equiv.swap y z) := by
  have H := (cgRobustFiberEquiv i z).apply_symm_apply
    (cgRobustRelabelFiber i y z (cgRobustFiberEquiv i y q))
  exact congrArg Subtype.val H

theorem cg_robust_swap_conjugate {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (i z : X) :
    p.trans (Equiv.swap (p i) z) = (Equiv.swap i (p.symm z)).trans p := by
  ext j
  by_cases a : j=i
  · subst j; simp
  · by_cases b : j=p.symm z
    · subst j; simp
    · have h : p j ≠ p i := fun E => a (p.injective E)
      have k : p j ≠ z := fun E => b (by simpa using congrArg p.symm E)
      simp [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne a b,
        Equiv.swap_apply_of_ne_of_ne h k]

theorem cg_robust_fiber_pair_bound {X : Type*} [Fintype X] [DecidableEq X]
    (i y z : X) (u : Equiv.Perm X → ℝ) (pos : ∀ p, 0 < u p) :
    cgRobustEntropyPair
      (cgRobustAvg (fun q => u (cgRobustPermFiber i y q)))
      (cgRobustAvg (fun q => u (cgRobustPermFiber i z q))) ≤
      cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        cgRobustEntropyPair (u p) (u ((Equiv.swap i (p.symm z)).trans p))) := by
  rw [← cg_robust_avg_equiv (cgRobustCouple i y z) (fun q => u (cgRobustPermFiber i z q))]
  apply (cg_robust_entropy_pair_avg _ _ (fun _ => pos _) (fun _ => pos _)).trans_eq
  congr 1
  funext q
  rw [cg_robust_couple_action]
  let p := cgRobustPermFiber i y q
  have E : p i = y := cg_robust_perm_fiber_apply _ _ _
  have K : p.trans (Equiv.swap y z) = (Equiv.swap i (p.symm z)).trans p := by
    conv_lhs => rw [← E]
    exact cg_robust_swap_conjugate p i z
  exact congrArg (fun s => cgRobustEntropyPair (u p) (u s)) K

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    cgRobustAvg (fun i => cgRobustAvg (fun j => f i j)) =
      cgRobustAvg (fun j => cgRobustAvg (fun i => f i j)) := by
  unfold cgRobustAvg
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

noncomputable def cgRobustSwapCost {X : Type*} [DecidableEq X] (u : Equiv.Perm X → ℝ)
    (p : Equiv.Perm X) (i j : X) :=
  cgRobustEntropyPair (u p) (u ((Equiv.swap i j).trans p))

theorem cg_robust_outer_entropy_bound {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (i : X) (u : Equiv.Perm X → ℝ) (pos : ∀ p, 0 < u p) :
    cgRobustEntropy (fun y : X => cgRobustAvg (fun q => u (cgRobustPermFiber i y q))) ≤
      (1/2:ℝ) * (Fintype.card X : ℝ)⁻¹ *
        cgRobustAvg (fun p => ∑ j,cgRobustSwapCost u p i j) := by
  let m (y : X) := cgRobustAvg (fun q => u (cgRobustPermFiber i y q))
  have M (y : X) : 0 < m y := cg_robust_avg_pos _ (fun _ => pos _)
  apply (cg_robust_entropy_complete m M).trans
  rw [cg_robust_avg_product]
  have F (y z : X) := cg_robust_fiber_pair_bound i y z u pos
  have B : (cgRobustAvg (fun y : X => cgRobustAvg (fun z : X => cgRobustEntropyPair (m y) (m z)))) ≤
      cgRobustAvg (fun y : X => cgRobustAvg (fun z : X => cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        cgRobustSwapCost u p i (p.symm z)))) :=
    cg_robust_avg_mono (fun y => cg_robust_avg_mono (fun z => F y z))
  apply (mul_le_mul_of_nonneg_left B (by norm_num)).trans_eq
  have H (y : X) :
      cgRobustAvg (fun z : X => cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        cgRobustSwapCost u p i (p.symm z))) =
      cgRobustAvg (fun q =>
        let p := cgRobustPermFiber i y q
        (Fintype.card X : ℝ)⁻¹ * ∑ j,cgRobustSwapCost u p i j) := by
    rw [cg_robust_avg_comm]
    congr 1
    funext q
    exact cg_robust_avg_equiv (cgRobustPermFiber i y q).symm
      (fun j => cgRobustSwapCost u (cgRobustPermFiber i y q) i j)
  simp_rw [H]
  rw [← cg_robust_avg_perm_fibers i
    (fun p => (Fintype.card X : ℝ)⁻¹ * ∑ j,cgRobustSwapCost u p i j),
    cg_robust_avg_const_mul]
  ring

@[simp] theorem cg_robust_swap_cost_diag {X : Type*} [DecidableEq X]
    (u : Equiv.Perm X → ℝ) (p : Equiv.Perm X) (i : X) :
    cgRobustSwapCost u p i i = 0 := by
  simp [cgRobustSwapCost,cgRobustEntropyPair]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_sum_complement {X : Type*} [Fintype X] [DecidableEq X]
    (i : X) (f : X → ℝ) :
    (∑ j : cgRobustExcept i, f j) = ∑ j : X, if j ≠ i then f j else 0 := by
  rw [← Finset.sum_filter (fun j => j ≠ i)]
  exact (Finset.sum_subtype _ (by simp) f).symm

/-- An ordered pair of distinct positions remains in exactly m-2 complements
of one point. Diagonal weights are zero, so no independent diagonal term
survives. -/
theorem cg_robust_count_excluded_pairs {X : Type*} [Fintype X] [DecidableEq X]
    (c : X → X → ℝ) (diag : ∀ i,c i i=0) :
    (∑ i : X, ∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i, c j k) =
      ((Fintype.card X-2 : ℕ) : ℝ) * ∑ j : X, ∑ k : X,c j k := by
  classical
  have E (i : X) :
      (∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i,c j k) =
        ∑ j : X, ∑ k : X, if j ≠ i ∧ k ≠ i then c j k else 0 := by
    simp_rw [cg_robust_sum_complement i]
    rw [cg_robust_sum_complement i (fun j => ∑ k : X, if k ≠ i then c j k else 0)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases J : j=i <;> simp [J]
  simp_rw [E]
  rw [Finset.sum_comm]
  have C (j k : X) :
      (∑ i : X, if j ≠ i ∧ k ≠ i then c j k else 0) =
        ((Fintype.card X-2 : ℕ) : ℝ) * c j k := by
    by_cases J : j=k
    · subst k
      simp [diag]
    · rw [← Finset.sum_filter (fun i => j ≠ i ∧ k ≠ i)]
      have S : (Finset.univ.filter (fun i => j ≠ i ∧ k ≠ i) : Finset X) =
          (Finset.univ.erase j).erase k := by
        ext i
        simp [Finset.mem_erase,ne_comm,and_comm]
      rw [S,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (by simp [Ne.symm J]),
        Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
      congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => C j k)

theorem cg_robust_fiber_swap {X : Type*} [DecidableEq X]
    (i y : X) (q : Equiv.Perm (cgRobustExcept i)) (j k : cgRobustExcept i) :
    cgRobustPermFiber i y ((Equiv.swap j k).trans q) =
      (Equiv.swap (j : X) (k : X)).trans (cgRobustPermFiber i y q) := by
  change ((Equiv.Perm.ofSubtype (q * Equiv.swap j k)).trans (Equiv.swap i y)) =
    (Equiv.swap (j : X) (k : X)).trans ((Equiv.Perm.ofSubtype q).trans (Equiv.swap i y))
  rw [map_mul,Equiv.Perm.ofSubtype_swap_eq]
  rfl

theorem cg_robust_card_except {X : Type*} [Fintype X] [DecidableEq X] (i : X) :
    Fintype.card (cgRobustExcept i) = Fintype.card X-1 := by
  rw [Fintype.card_subtype_compl]
  have E : Fintype.card {x : X // x=i} = 1 :=
    Fintype.card_unique
  rw [E]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

universe u
theorem cg_robust_avg_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    cgRobustAvg (fun i => f i + g i) = cgRobustAvg f + cgRobustAvg g := by
  simp only [cgRobustAvg,Finset.sum_add_distrib,mul_add]

theorem cg_robust_avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    cgRobustAvg (fun _ : X => c) = c := by
  have E : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X).ne'
  simp only [cgRobustAvg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ E,one_mul]

theorem cg_robust_avg_sum {X Y : Type*} [Fintype X]
    (F : Finset Y) (f : X → Y → ℝ) :
    cgRobustAvg (fun i => ∑ j ∈ F,f i j) = ∑ j ∈ F,cgRobustAvg (fun i => f i j) := by
  unfold cgRobustAvg
  rw [← Finset.mul_sum,Finset.sum_comm]

noncomputable def cgRobustDirichlet {X : Type*} [Fintype X] [DecidableEq X]
    (u : Equiv.Perm X → ℝ) :=
  cgRobustAvg (fun p => ∑ i : X,∑ j : X,cgRobustSwapCost u p i j)

theorem cg_robust_pair_nonnegative (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ cgRobustEntropyPair a b := by
  unfold cgRobustEntropyPair
  by_cases H : a≤b
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr H)
      (sub_nonpos.mpr (Real.log_le_log ha H))
  · have K := (le_of_not_ge H)
    exact mul_nonneg (sub_nonneg.mpr K) (sub_nonneg.mpr (Real.log_le_log hb K))

theorem cg_robust_dirichlet_nonnegative {X : Type*} [Fintype X] [DecidableEq X]
    (u : Equiv.Perm X → ℝ) (pos : ∀ p,0 < u p) :
    0 ≤ cgRobustDirichlet u := by
  unfold cgRobustDirichlet cgRobustAvg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => cg_robust_pair_nonnegative _ _ (pos _) (pos _)))))

set_option maxHeartbeats 1500000 in
theorem cg_robust_perm_entropy_step {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (m2 : 2 ≤ Fintype.card X) (u : Equiv.Perm X → ℝ) (pos : ∀ p,0 < u p)
    (ih : ∀ i : X, ∀ g : Equiv.Perm (cgRobustExcept i) → ℝ, (∀ p,0 < g p) →
      cgRobustEntropy g ≤ (2*(Fintype.card (cgRobustExcept i):ℝ))⁻¹ * cgRobustDirichlet g) :
    cgRobustEntropy u ≤ (2*(Fintype.card X:ℝ))⁻¹ * cgRobustDirichlet u := by
  let m := (Fintype.card X:ℝ)
  let c := (2*(m-1))⁻¹
  let D := cgRobustDirichlet u
  have mp : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < Fintype.card X by omega)
  have mm : 1 < m := by dsimp [m]; exact_mod_cast (show 1 < Fintype.card X by omega)
  have cp : 0 < c := by dsimp [c]; positivity
  have E (i : X) :
      cgRobustEntropy u ≤ (1/2:ℝ)*m⁻¹*(cgRobustAvg (fun p => ∑ j,cgRobustSwapCost u p i j)) +
        c * cgRobustAvg (fun p => ∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i,
          cgRobustSwapCost u p j k) := by
    rw [cg_robust_entropy_perm_fibers i u]
    apply add_le_add (cg_robust_outer_entropy_bound i u pos)
    have R (y : X) :
        cgRobustEntropy (fun q => u (cgRobustPermFiber i y q)) ≤
          c * cgRobustAvg (fun q => ∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,
            cgRobustSwapCost u (cgRobustPermFiber i y q) j k) := by
      have H := ih i (fun q => u (cgRobustPermFiber i y q)) (fun _ => pos _)
      rw [cg_robust_card_except, Nat.cast_sub (show 1≤Fintype.card X by omega), Nat.cast_one] at H
      dsimp [c,m,cgRobustDirichlet] at *
      simpa only [cgRobustSwapCost,cg_robust_fiber_swap] using H
    apply (cg_robust_avg_mono R).trans_eq
    rw [cg_robust_avg_const_mul]
    congr 1
    exact (cg_robust_avg_perm_fibers i (fun p => ∑ j : cgRobustExcept i, ∑ k : cgRobustExcept i,
      cgRobustSwapCost u p j k)).symm
  have A := cg_robust_avg_mono E
  rw [cg_robust_avg_const,cg_robust_avg_add,cg_robust_avg_const_mul,cg_robust_avg_const_mul] at A
  have T : cgRobustAvg (fun i : X => cgRobustAvg (fun p => ∑ j,cgRobustSwapCost u p i j)) = m⁻¹*D := by
    rw [cg_robust_avg_comm]
    change cgRobustAvg (fun p => m⁻¹ * ∑ i : X,∑ j,cgRobustSwapCost u p i j) = _
    rw [cg_robust_avg_const_mul]
    rfl
  have S : (cgRobustAvg (fun i : X => cgRobustAvg (fun p => ∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,
      cgRobustSwapCost u p j k))) = m⁻¹*((m-2)*D) := by
    change m⁻¹ * (∑ i : X,cgRobustAvg (fun p => ∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,
      cgRobustSwapCost u p j k)) = _
    rw [← cg_robust_avg_sum]
    have H (p : Equiv.Perm X) :
        (∑ i : X,∑ j : cgRobustExcept i,∑ k : cgRobustExcept i,cgRobustSwapCost u p j k) =
        (m-2)* (∑ j : X, ∑ k : X,cgRobustSwapCost u p j k) := by
      have B := cg_robust_count_excluded_pairs (fun j k => cgRobustSwapCost u p j k)
        (fun j => cg_robust_swap_cost_diag u p j)
      simpa only [Nat.cast_sub m2,Nat.cast_ofNat,m] using B
    simp_rw [H]
    rw [cg_robust_avg_const_mul]
    rfl
  rw [T,S] at A
  have coeff : (1/2:ℝ)*m⁻¹*m⁻¹+c*m⁻¹*(m-2) ≤ (2*m)⁻¹ := by
    have B : 0 < m-1 := by linarith
    dsimp [c]
    field_simp [mp.ne', B.ne'] <;> nlinarith
  have Z : 0≤D := cg_robust_dirichlet_nonnegative u pos
  exact A.trans (by
    convert mul_le_mul_of_nonneg_right coeff Z using 1 <;> ring)

set_option maxHeartbeats 1900000 in
/-- Modified log-Sobolev inequality for uniform permutations, with ordered
transposition energy. This is proved by conditioning, not assumed. -/
theorem cg_robust_perm_mlsi {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
    (u : Equiv.Perm X → ℝ) (pos : ∀ p,0 < u p) :
    cgRobustEntropy u ≤ (2*(Fintype.card X:ℝ))⁻¹ * cgRobustDirichlet u := by
  let P (n : ℕ) := ∀ (Y : Type u) [Fintype Y] [DecidableEq Y] [Nonempty Y],
    Fintype.card Y = n → ∀ g : Equiv.Perm Y → ℝ, (∀ p,0 < g p) →
      cgRobustEntropy g ≤ (2*(Fintype.card Y:ℝ))⁻¹ * cgRobustDirichlet g
  have run (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Y _ _ _ card g gpos
      by_cases m2 : 2 ≤ Fintype.card Y
      · apply cg_robust_perm_entropy_step m2 g gpos
        intro i v h
        have C := cg_robust_card_except i
        letI : Nonempty (cgRobustExcept i) := Fintype.card_pos_iff.mp (by omega)
        exact ih (Fintype.card (cgRobustExcept i)) (by omega) _ rfl v h
      · have SS : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have eq : g = fun _ => g (Equiv.refl Y) := by
          funext p
          congr 1
          ext x
          exact SS.elim _ _
        have Z : cgRobustEntropy g=0 := by rw [eq]; simp [cgRobustEntropy,cg_robust_avg_const]
        rw [Z]
        exact mul_nonneg (by positivity) (cg_robust_dirichlet_nonnegative g gpos)
  exact run (Fintype.card X) X rfl u pos

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_entropy_pair_comm (a b : ℝ) :
    cgRobustEntropyPair a b = cgRobustEntropyPair b a := by
  unfold cgRobustEntropyPair; ring

theorem cg_robust_expair_le (x y : ℝ) :
    cgRobustEntropyPair (Real.exp x) (Real.exp y) ≤
      (x-y)^2*(Real.exp x+Real.exp y) := by
  have P (a b : ℝ) (H : b≤a) : cgRobustEntropyPair (Real.exp a) (Real.exp b) ≤
      (a-b)^2*(Real.exp a+Real.exp b) := by
    have B : (Real.exp a-Real.exp b) ≤ Real.exp a*(a-b) := by
      have E : Real.exp a * Real.exp (b-a) = Real.exp b := by rw [← Real.exp_add]; ring_nf
      have L := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_nonneg a)
      rw [E] at L
      linarith
    unfold cgRobustEntropyPair
    rw [Real.log_exp,Real.log_exp]
    apply (mul_le_mul_of_nonneg_right B (sub_nonneg.mpr H)).trans
    calc
      _ = (a-b)^2*Real.exp a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.exp_nonneg b]) (sq_nonneg _)
  rcases le_total y x with h|h
  · exact P x y h
  · rw [cg_robust_entropy_pair_comm]
    have E : (x-y)^2*(Real.exp x+Real.exp y) = (y-x)^2*(Real.exp y+Real.exp x) := by ring
    rw [E]
    exact P y x h

theorem cg_robust_swap_avg_symm {X : Type*} [Fintype X] [DecidableEq X]
    (i j : X) (f : Equiv.Perm X → ℝ) :
    cgRobustAvg (fun p => f ((Equiv.swap i j).trans p)) = cgRobustAvg f :=
  cg_robust_perm_precomposition f (Equiv.swap i j)

theorem cg_robust_swap_twice {X : Type*} [DecidableEq X] (i j : X) (p : Equiv.Perm X) :
    (Equiv.swap i j).trans ((Equiv.swap i j).trans p) = p := by
  ext k
  simp

set_option maxHeartbeats 1300000 in
/-- Apply the permutation entropy bound to a positive exponential. The
result depends only on the uniform deterministic squared-swap bound. -/
theorem cg_robust_entropy_exp_bound {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : Equiv.Perm X → ℝ) (V : ℝ)
    (grad : ∀ p, (∑ i : X,∑ j : X,(f p-f ((Equiv.swap i j).trans p))^2) ≤ V)
    (t : ℝ) :
    cgRobustEntropy (fun p => Real.exp (t*f p)) ≤
      (V/(Fintype.card X:ℝ))*t^2*cgRobustAvg (fun p => Real.exp (t*f p)) := by
  let e (p : Equiv.Perm X) := Real.exp (t*f p)
  let d (p : Equiv.Perm X) (i j : X) := (f p-f ((Equiv.swap i j).trans p))^2
  let m := (Fintype.card X:ℝ)
  have mp : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have ep (p : Equiv.Perm X) : 0 < e p := Real.exp_pos _
  have P (p : Equiv.Perm X) (i j : X) :
      cgRobustSwapCost e p i j ≤ t^2*(d p i j*e p+d p i j*e ((Equiv.swap i j).trans p)) := by
    unfold cgRobustSwapCost
    have H := cg_robust_expair_le (t*f p) (t*f ((Equiv.swap i j).trans p))
    apply H.trans_eq
    dsimp [d,e]
    ring
  have E (i j : X) :
    cgRobustAvg (fun p => d p i j*e ((Equiv.swap i j).trans p)) =
      cgRobustAvg (fun p => d p i j*e p) := by
    rw [← cg_robust_swap_avg_symm i j (fun p => d p i j*e p)]
    congr 1
    funext p
    have D : d ((Equiv.swap i j).trans p) i j=d p i j := by
      unfold d
      rw [cg_robust_swap_twice]
      ring
    simp [D]
  apply (cg_robust_perm_mlsi e ep).trans
  have U : cgRobustDirichlet e ≤
      cgRobustAvg (fun p => ∑ i : X,∑ j : X,t^2*(d p i j*e p+d p i j*e ((Equiv.swap i j).trans p))) :=
    cg_robust_avg_mono (fun p => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => P p i j)))
  have S : cgRobustAvg (fun p => ∑ i : X,∑ j : X,
      t^2*(d p i j*e p+d p i j*e ((Equiv.swap i j).trans p))) ≤
      2*t^2*V*cgRobustAvg e := by
    rw [cg_robust_avg_sum]
    simp_rw [cg_robust_avg_sum, cg_robust_avg_const_mul,cg_robust_avg_add,E]
    have K (i j : X) :
        t^2*(cgRobustAvg (fun p => d p i j*e p)+cgRobustAvg (fun p => d p i j*e p)) =
          (2*t^2)*cgRobustAvg (fun p => d p i j*e p) := by ring
    simp_rw [K,← Finset.mul_sum,← cg_robust_avg_sum]
    rw [mul_assoc (2*t^2) V]
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ 2*t^2 by positivity)
    rw [← cg_robust_avg_const_mul]
    apply cg_robust_avg_mono
    intro p
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (grad p) (ep p).le
  apply (mul_le_mul_of_nonneg_left (U.trans S) (by positivity)).trans_eq
  change (2*m)⁻¹*(2*t^2*V*cgRobustAvg e) = _
  field_simp [mp.ne'] <;> ring

end CondGeoVerif.Supplement

open Filter Set
open scoped Topology
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1300000 in
/-- Scalar Herbst inequality. The derivative control of F(t)/t is integrated
on the positive half-line, then the secant limit at zero is used. -/
theorem cg_robust_herbst_scalar (F F' : ℝ → ℝ) (a : ℝ) (atZero : F 0=0)
    (diff : ∀ t,HasDerivAt F (F' t) t)
    (energy : ∀ t,0 < t → t*F' t-F t≤a*t^2)
    (t : ℝ) (tp : 0 < t) :
    F t ≤ F' 0*t + a*t^2 := by
  let G (s : ℝ) := F s/s-a*s
  let DG (s : ℝ) := (F' s*s-F s)/s^2-a
  have B (s : ℝ) (sp : 0 < s) : HasDerivAt G (DG s) s := by
    simpa only [G,DG,id, Pi.div_def, Pi.sub_def,mul_one] using
      (((diff s).div (hasDerivAt_id s) sp.ne').sub ((hasDerivAt_id s).const_mul a))
  have ant : AntitoneOn G (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0:ℝ))
    · exact fun s hs => (B s hs).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun s hs => (B s hs).hasDerivWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro s hs
      have Q : 0 < s := hs
      apply sub_nonpos.mpr
      exact (div_le_iff₀ (sq_pos_of_pos Q)).mpr (by simpa [mul_comm] using energy s Q)
  have lim1 : Tendsto (fun s => F s/s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (F' 0)) := by
    have H := (hasDerivAt_iff_tendsto_slope.mp (diff 0))
    rw [slope_fun_def_field,atZero] at H
    simp only [sub_zero] at H
    apply H.mono_left
    apply nhdsWithin_mono
    intro x hx
    exact (ne_of_gt hx.1)
  have lim2 : Tendsto (fun s : ℝ => a*s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℝ => a*s) 0 :=
      continuousAt_const.mul continuousAt_id
    have E : Tendsto (fun s : ℝ => a*s) (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (a*0)) := H.continuousWithinAt
    simpa only [mul_zero] using E
  have lim : Tendsto G (𝓝[Set.Ioo (0:ℝ) t] 0) (𝓝 (F' 0)) := by
    simpa only [G,sub_zero] using lim1.sub lim2
  haveI : NeBot (𝓝[Set.Ioo (0:ℝ) t] 0) := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo tp.ne]
    exact ⟨le_rfl,tp.le⟩
  have bound : G t ≤ F' 0 :=
    ge_of_tendsto lim (eventually_mem_nhdsWithin.mono (fun s hs => ant hs.1 tp hs.2.le))
  have J : F t/t ≤ F' 0+a*t := by dsimp [G] at bound; linarith
  have K := (div_le_iff₀ tp).mp J
  nlinarith

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustMGF {Y : Type*} [Fintype Y] (f : Y → ℝ) (t : ℝ) :=
  cgRobustAvg (fun p => Real.exp (t*f p))

theorem cg_robust_mgf_pos {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) (t : ℝ) : 0 < cgRobustMGF f t :=
  cg_robust_avg_pos _ (fun _ => Real.exp_pos _)

theorem cg_robust_mgf_deriv {Y : Type*} [Fintype Y] (f : Y → ℝ) (t : ℝ) :
    HasDerivAt (cgRobustMGF f)
      (cgRobustAvg (fun p => f p*Real.exp (t*f p))) t := by
  unfold cgRobustMGF cgRobustAvg
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  have B := ((hasDerivAt_id t).mul_const (f i)).exp
  simpa only [id,one_mul,mul_one,mul_comm] using B

set_option maxHeartbeats 1300000 in
theorem cg_robust_perm_log_mgf {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : Equiv.Perm X → ℝ) (V : ℝ)
    (grad : ∀ p, (∑ i : X,∑ j : X,(f p-f ((Equiv.swap i j).trans p))^2) ≤ V)
    (t : ℝ) (tp : 0 < t) :
    Real.log (cgRobustMGF f t) ≤ cgRobustAvg f*t + (V/(Fintype.card X:ℝ))*t^2 := by
  let Z := cgRobustMGF f
  let D (t : ℝ) := cgRobustAvg (fun p => f p*Real.exp (t*f p))
  let F (t : ℝ) := Real.log (Z t)
  let dF (t : ℝ) := D t/Z t
  let a := V/(Fintype.card X:ℝ)
  have Z0 : Z 0=1 := by simp [Z,cgRobustMGF,cg_robust_avg_const]
  have F0 : F 0=0 := by simp [F,Z0]
  have D0 : dF 0=cgRobustAvg f := by simp [dF,D,Z0]
  have deriv (s : ℝ) : HasDerivAt F (dF s) s :=
    (cg_robust_mgf_deriv f s).log (cg_robust_mgf_pos f s).ne'
  have E (s : ℝ) (sp : 0 < s) : s*dF s-F s ≤ a*s^2 := by
    have H := cg_robust_entropy_exp_bound f V grad s
    unfold cgRobustEntropy at H
    simp_rw [Real.log_exp] at H
    have K : (cgRobustAvg (fun p => Real.exp (s*f p)*(s*f p))) = s*D s := by
      conv_lhs =>
        arg 1
        ext p
        rw [show Real.exp (s*f p)*(s*f p)=s*(f p*Real.exp (s*f p)) by ring]
      exact cg_robust_avg_const_mul _ _
    rw [K] at H
    change s*D s-Z s*F s ≤ a*s^2*Z s at H
    have P := cg_robust_mgf_pos f s
    -- Cancel the normalizer without losing the sign.
    dsimp [dF]
    change 0 < Z s at P
    rw [← mul_div_assoc]
    apply le_of_mul_le_mul_right _ P
    rw [sub_mul,div_mul_cancel₀ _ P.ne']
    simpa only [mul_comm (F s)] using H
  exact (cg_robust_herbst_scalar F dF a F0 deriv E t tp).trans_eq (by rw [D0])

theorem cg_robust_perm_centered_mgf {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (f : Equiv.Perm X → ℝ) (V : ℝ)
    (grad : ∀ p, (∑ i : X,∑ j : X,(f p-f ((Equiv.swap i j).trans p))^2) ≤ V)
    (t : ℝ) :
    cgRobustMGF (fun p => f p - cgRobustAvg f) t ≤
      Real.exp ((V/(Fintype.card X:ℝ))*t^2) := by
  have P (g : Equiv.Perm X → ℝ)
      (B : ∀ p, (∑ i : X,∑ j : X,(g p-g ((Equiv.swap i j).trans p))^2) ≤ V)
      (s : ℝ) (sp : 0 < s) :
      cgRobustMGF (fun p => g p-cgRobustAvg g) s ≤ Real.exp ((V/(Fintype.card X:ℝ))*s^2) := by
    have H := cg_robust_perm_log_mgf g V B s sp
    let A := cgRobustAvg g
    have R : cgRobustMGF (fun p => g p-A) s = Real.exp (-(s*A))*cgRobustMGF g s := by
      unfold cgRobustMGF
      simp_rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm _ (Real.exp (-(s*A)))]
      exact cg_robust_avg_const_mul _ _
    rw [R]
    have K := Real.exp_le_exp.mpr H
    rw [Real.exp_log (cg_robust_mgf_pos g s)] at K
    apply (mul_le_mul_of_nonneg_left K (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    dsimp [A]
    ring
  rcases lt_trichotomy t 0 with tn|tz|tp
  · have gn (p : Equiv.Perm X) :
        (∑ i : X,∑ j : X,(-f p - -f ((Equiv.swap i j).trans p))^2) ≤ V := by
      have E (a b : ℝ) : (-a- -b)^2=(a-b)^2 := by ring
      simpa only [E] using grad p
    have H := P (fun p => -f p) gn (-t) (by linarith)
    have A : cgRobustAvg (fun p => -f p) = -cgRobustAvg f := by
      unfold cgRobustAvg
      rw [Finset.sum_neg_distrib,mul_neg]
    rw [A] at H
    have S : cgRobustMGF (fun p => -f p - -cgRobustAvg f) (-t) =
        cgRobustMGF (fun p => f p-cgRobustAvg f) t := by
      unfold cgRobustMGF
      congr 1
      funext p
      congr 1
      ring
    simpa only [S,even_two.neg_pow] using H
  · subst t
    simp [cgRobustMGF,cg_robust_avg_const]
  · exact P f grad t tp

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustLp {Y : Type*} [Fintype Y] (f : Y → ℝ) (p : ℝ) :=
  (cgRobustAvg (fun i => |f i|^p))^(1/p)

theorem cg_robust_power_le_exp (x p s : ℝ) (x0 : 0 ≤ x) (pp : 0 < p) (sp : 0 < s) :
    x^p ≤ (p/s)^p*Real.exp (s*x) := by
  by_cases H : x=0
  · simp [H,Real.zero_rpow pp.ne']
    positivity
  have P : 0 < x := lt_of_le_of_ne x0 (Ne.symm H)
  let y := s*x/p
  have Y : 0 < y := div_pos (mul_pos sp P) pp
  have L : Real.log y*p ≤ s*x := by
    have B := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos Y) pp.le
    have K : y*p=s*x := div_mul_cancel₀ _ pp.ne'
    linarith
  have A : x = (p/s)*y := by dsimp [y]; field_simp [sp.ne',pp.ne']
  calc
    x^p = (p/s)^p*y^p := by
      conv_lhs => rw [A]
      exact Real.mul_rpow (div_nonneg pp.le sp.le) Y.le
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.rpow_def_of_pos Y p ▸ Real.exp_le_exp.mpr L))
      (Real.rpow_nonneg (div_nonneg pp.le sp.le) _)

set_option maxHeartbeats 1300000 in
/-- A positive exponential-moment envelope gives a real Lp bound directly;
no integer rounding, gamma functions or central-moment triangle lemma. -/
theorem cg_robust_lp_of_log_mgf {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) (p B a : ℝ) (pp : 0 < p) (Bp : 0 < B)
    (nonneg : ∀ i,0≤f i) (mean : cgRobustAvg f≤B) (quad : a*p≤B^2)
    (mgf : ∀ t,0 < t → Real.log (cgRobustMGF f t)≤cgRobustAvg f*t + a*t^2) :
    cgRobustLp f p ≤ Real.exp 2 * B := by
  let t := p/B
  have tp : 0 < t := div_pos pp Bp
  have tB : t*B=p := div_mul_cancel₀ _ Bp.ne'
  have first : cgRobustAvg f*t≤p := (mul_le_mul_of_nonneg_right mean tp.le).trans_eq (by linarith)
  have second : a*t^2≤p := by
    dsimp [t]
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos Bp)).mpr
    have H := mul_le_mul_of_nonneg_right quad pp.le
    nlinarith
  have L : Real.log (cgRobustMGF f t) ≤ 2*p := by linarith [mgf t tp]
  have E := Real.exp_le_exp.mpr L
  rw [Real.exp_log (cg_robust_mgf_pos f t)] at E
  have b : p/t=B := by dsimp [t]; field_simp [pp.ne',Bp.ne']
  have O (i : Y) : |f i|^p≤B^p*Real.exp (t*f i) := by
    rw [abs_of_nonneg (nonneg i), ← b]
    exact cg_robust_power_le_exp _ _ _ (nonneg i) pp tp
  have A := cg_robust_avg_mono O
  rw [cg_robust_avg_const_mul] at A
  change cgRobustAvg (fun i => |f i|^p) ≤ B^p * cgRobustMGF f t at A
  have U := A.trans (mul_le_mul_of_nonneg_left E (Real.rpow_nonneg Bp.le _))
  have Z : 0≤cgRobustAvg (fun i => |f i|^p) := by
    unfold cgRobustAvg
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  unfold cgRobustLp
  apply (Real.rpow_le_rpow Z U (by positivity)).trans_eq
  rw [Real.exp_mul,← Real.mul_rpow Bp.le (Real.exp_pos _).le,
    ← Real.rpow_mul (by positivity : 0≤B*Real.exp 2),mul_one_div_cancel pp.ne',Real.rpow_one]
  ring

theorem cg_robust_avg_le_sqrt_square {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) : cgRobustAvg f ≤ Real.sqrt (cgRobustAvg (fun i => (f i)^2)) := by
  have C : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) f (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have B : (cgRobustAvg f)^2≤cgRobustAvg (fun i => (f i)^2) := by
    unfold cgRobustAvg
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq
    field_simp [C.ne'] <;> ring
  have Z : 0 ≤ cgRobustAvg (fun i => (f i)^2) := by
    unfold cgRobustAvg
    exact mul_nonneg (inv_nonneg.mpr C.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  nlinarith [Real.sq_sqrt Z,Real.sqrt_nonneg (cgRobustAvg (fun i => (f i)^2))]

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Claim 4.6 in the registered double-corruption development. This route
uses a finite permutation entropy argument and real exponential moments. -/
theorem cg_robust_doublecorr_46 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → ∀ v : Fin (N * n) → Vec d,
        ∑ k, v k = 0 →
        (∀ u : Vec d, (1 / ((N : ℝ) * n)) * ∑ k, (inner ℝ u (v k)) ^ 2 ≤ ‖u‖ ^ 2) →
        ∀ (h : Vec d) (p : ℝ), 2 ≤ p →
          permLp (N * n) p (gH v h) ≤
            C * (‖h‖ * (1 / Real.sqrt n + Real.sqrt (p / ((N : ℝ) * n)))) := by
  refine ⟨3*Real.exp 2,by positivity,?_⟩
  intro N n d Np np v center cov h p hp
  have P : 0 < p := by linarith
  by_cases Z : h=0
  · subst h
    simp [permLp,permAvg,gH,Real.zero_rpow P.ne',Real.zero_rpow (inv_ne_zero P.ne')]
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr Z
  let f := gH v h
  let m := (N:ℝ)*n
  let a := 8*‖h‖^2/m
  let r := Real.sqrt (p/m)
  let Ninv := 1/Real.sqrt (n:ℝ)
  let B := ‖h‖*(Ninv+3*r)
  have mp : 0 < m := mul_pos (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast (show 0 < n by omega))
  have rr : 0≤r := Real.sqrt_nonneg _
  have ns : 0< (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ip : 0 < Ninv := div_pos zero_lt_one (Real.sqrt_pos.mpr ns)
  have bp : 0 < B := by dsimp [B]; positivity
  have mean : cgRobustAvg f≤B := by
    have H := cg_robust_batch_G_second (show 0 < N by omega) (show 0 < n by omega) v h center (cov h)
    have Q := (cg_robust_avg_le_sqrt_square f).trans (Real.sqrt_le_sqrt H)
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hn.le] at Q
    apply Q.trans
    unfold B Ninv
    rw [div_eq_mul_inv, one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hn.le
  have A : a*p≤B^2 := by
    have D : r^2=p/m := Real.sq_sqrt (div_nonneg P.le mp.le)
    have K : 0≤3*‖h‖*r := by positivity
    have T : 3*‖h‖*r ≤ B := by
      unfold B
      nlinarith [mul_nonneg hn.le ip.le]
    apply le_trans _ (pow_le_pow_left₀ K T 2)
    have F : a*p=8*‖h‖^2*r^2 := by
      rw [D]
      unfold a
      ring
    rw [F]
    nlinarith [mul_nonneg (sq_nonneg ‖h‖) (sq_nonneg r)]
  have nonneg (q : Equiv.Perm (Fin (N*n))) : 0≤f q := by
    unfold f gH
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  letI : Nonempty (Fin (N*n)) := ⟨⟨0,Nat.mul_pos (by omega) (by omega)⟩⟩
  have H := cg_robust_lp_of_log_mgf f p B a P bp nonneg mean A (fun t tp => by
    simpa only [a,m,Fintype.card_fin,Nat.cast_mul] using
      (cg_robust_perm_log_mgf f (8*‖h‖^2)
        (cg_robust_batch_swap_gradient (show 0 < N by omega) (show 0 < n by omega) v h (cov h)) t tp))
  apply H.trans
  change Real.exp 2 * (‖h‖*(Ninv+3*r)) ≤ 3*Real.exp 2*(‖h‖*(Ninv+r))
  nlinarith [mul_nonneg (mul_nonneg (Real.exp_nonneg 2) hn.le) ip.le]

end CondGeoVerif.Supplement

open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_avg_abs_power_nonneg {Y : Type*} [Fintype Y] (f : Y → ℝ) (p : ℝ) :
    0 ≤ cgRobustAvg (fun i => |f i|^p) := by
  unfold cgRobustAvg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))

theorem cg_robust_lp_mono_exponent {Y : Type*} [Fintype Y] [Nonempty Y]
    (f : Y → ℝ) (p r : ℝ) (pp : 0 < p) (pr : p≤r) :
    cgRobustLp f p≤cgRobustLp f r := by
  let c := (Fintype.card Y : ℝ)
  have cp : 0 < c := by dsimp [c]; exact_mod_cast Fintype.card_pos
  have rp : 0 < r := pp.trans_le pr
  have H := Real.arith_mean_le_rpow_mean (Finset.univ : Finset Y)
    (fun _ => c⁻¹) (fun i => |f i|^p)
    (fun _ _ => (inv_pos.mpr cp).le)
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ cp.ne')
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    ((le_div_iff₀ pp).mpr (by simpa using pr))
  simp_rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ pp.ne', ← Finset.mul_sum] at H
  change cgRobustAvg (fun i => |f i|^p) ≤ (cgRobustAvg (fun i => |f i|^r))^(1/(r/p)) at H
  unfold cgRobustLp
  apply (Real.rpow_le_rpow (cg_robust_avg_abs_power_nonneg f p) H (by positivity)).trans_eq
  rw [← Real.rpow_mul (cg_robust_avg_abs_power_nonneg f r)]
  congr 1
  field_simp [pp.ne',rp.ne']

theorem cg_robust_lp_power {Y : Type*} [Fintype Y] (f : Y → ℝ) (p : ℝ) (pp : 0 < p) :
    (cgRobustLp f p)^p = cgRobustAvg (fun i => |f i|^p) := by
  unfold cgRobustLp
  rw [← Real.rpow_mul (cg_robust_avg_abs_power_nonneg f p),one_div_mul_cancel pp.ne',Real.rpow_one]

set_option maxHeartbeats 1300000 in
/-- A finite family covers a nonnegative function pointwise. Its moment
cost is a cardinality factor rather than a union over independent events. -/
theorem cg_robust_lp_finite_cover {Y I : Type*} [Fintype Y]
    (S : Finset I) (f : Y → ℝ) (g : I → Y → ℝ)
    (p K B : ℝ) (pp : 0 < p) (K0 : 0≤K) (B0 : 0≤B)
    (f0 : ∀ i,0≤f i) (g0 : ∀ j ∈ S,∀ i,0≤g j i)
    (cover : ∀ i,∃ j ∈ S, f i≤K*g j i)
    (dir : ∀ j ∈ S,cgRobustLp (g j) p≤B) :
    cgRobustLp f p ≤ K*((S.card:ℝ)^(1/p))*B := by
  classical
  have H (i : Y) : |f i|^p ≤ K^p*∑ j ∈ S,|g j i|^p := by
    obtain ⟨j,hj,E⟩ := cover i
    have H := Real.rpow_le_rpow (f0 i) E pp.le
    rw [Real.mul_rpow K0 (g0 j hj i)] at H
    rw [abs_of_nonneg (f0 i)]
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg K0 _)
    rw [← abs_of_nonneg (g0 j hj i)]
    exact Finset.single_le_sum (f:=fun k => |g k i|^p)
      (fun k _ => Real.rpow_nonneg (abs_nonneg _) _) hj
  have A := cg_robust_avg_mono H
  rw [cg_robust_avg_const_mul,cg_robust_avg_sum] at A
  have T (j : I) (hj : j ∈ S) : cgRobustAvg (fun i => |g j i|^p)≤B^p := by
    rw [← cg_robust_lp_power _ _ pp]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (cg_robust_avg_abs_power_nonneg (g j) p) _)
      (dir j hj) pp.le
  have R := A.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum T) (Real.rpow_nonneg K0 _))
  simp only [Finset.sum_const,nsmul_eq_mul] at R
  have RHS : K^p * ((S.card:ℝ)*B^p) = (K*((S.card:ℝ)^(1/p))*B)^p := by
    rw [Real.mul_rpow (by positivity) B0,Real.mul_rpow K0 (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _),one_div_mul_cancel pp.ne',Real.rpow_one,mul_assoc]
  rw [RHS] at R
  unfold cgRobustLp
  apply (Real.rpow_le_rpow (cg_robust_avg_abs_power_nonneg f p) R (by positivity)).trans_eq
  rw [← Real.rpow_mul (by positivity : 0≤K*((S.card:ℝ)^(1/p))*B),
    mul_one_div_cancel pp.ne',Real.rpow_one]

end CondGeoVerif.Supplement

open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

/-- Deterministic maximum-case ceiling. It supplies the native bound when
p ≥ N n, and is also a check against blowups in concentration arguments. -/
theorem cg_robust_batch_G_pointwise {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2)
    (p : Equiv.Perm (Fin (N*n))) : gH v h p ≤ ‖h‖ := by
  let x k := inner ℝ h (v k)
  let a := (N:ℝ)*(n:ℝ)
  have ap : 0 < a := mul_pos (by exact_mod_cast Np) (by exact_mod_cast np)
  have A : (∑ i : Fin N, ∑ j : Fin n, |x (p (finProdFinEquiv (i,j)))|) =
      ∑ k,|x k| := by
    rw [← Finset.sum_product']
    change (∑ q : Fin N × Fin n, |x (p (finProdFinEquiv q))|) = _
    exact (finProdFinEquiv.sum_comp (fun j => |x (p j)|)).trans (Equiv.sum_comp p (fun j => |x j|))
  have C : ((∑ k,|x k|)/a)^2 ≤ ‖h‖^2 := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (N*n)))
      (fun i => |x i|) (fun _ => (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.cast_mul,nsmul_eq_mul,mul_one,sq_abs] at H
    have K : (∑ k,x k^2)/a ≤ ‖h‖^2 := by
      simpa only [one_div, div_eq_inv_mul,mul_one,x,a] using cov
    have T : (∑ k,|x k|)^2 ≤ a^2*‖h‖^2 := by
      have B := (div_le_iff₀ ap).mp K
      exact H.trans (by dsimp [a] at *; nlinarith [mul_le_mul_of_nonneg_right B ap.le])
    rw [div_pow]
    exact (div_le_iff₀ (by positivity : 0 < a^2)).mpr (by simpa [mul_comm] using T)
  have aver : (∑ k,|x k|)/a ≤ ‖h‖ := by
    have R : 0 ≤ (∑ k,|x k|)/a := by positivity
    nlinarith [norm_nonneg h]
  apply le_trans _ aver
  unfold gH
  calc
    _ ≤ (N:ℝ)⁻¹*(∑ i : Fin N, (n:ℝ)⁻¹*(∑ j : Fin n, |x (p (finProdFinEquiv (i,j)))|)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum
      intro i _
      unfold batchMean
      rw [real_inner_smul_right,inner_sum,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [← Finset.mul_sum,A]
      simp only [a,mul_inv,div_eq_inv_mul,mul_assoc]

/-- Trivial high-moment endpoint of the registered claim. The moderate real
p regime still requires permutation concentration. -/
theorem cg_robust_batch_G_Lp_cap {N n d : ℕ} (Np : 0 < N) (np : 0 < n)
    (v : Fin (N*n) → Vec d) (h : Vec d) (p : ℝ) (pp : 0 < p)
    (cov : (1/((N:ℝ)*n))*(∑ k,(inner ℝ h (v k))^2) ≤ ‖h‖^2) :
    permLp (N*n) p (gH v h) ≤ ‖h‖ := by
  let X := Fin (N*n)
  have f0 (q : Equiv.Perm X) : 0 ≤ gH v h q := by unfold gH; positivity
  have large (q : Equiv.Perm X) : |gH v h q|^p ≤ ‖h‖^p := by
    rw [abs_of_nonneg (f0 q)]
    exact Real.rpow_le_rpow (f0 q) (cg_robust_batch_G_pointwise Np np v h cov q) pp.le
  have V := cg_robust_perm_avg_mono (fun q : Equiv.Perm X => |gH v h q|^p) (fun _ => ‖h‖^p) large
  have card : (Fintype.card (Equiv.Perm X) : ℝ) ≠ 0 := by
    exact_mod_cast ((Fintype.card_pos_iff.mpr ⟨Equiv.refl X⟩).ne')
  have A : cgRobustPermAverage (fun _ : Equiv.Perm X => ‖h‖^p) = ‖h‖^p := by
    simp [cgRobustPermAverage,Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ card]
  rw [A] at V
  have Z : 0 ≤ cgRobustPermAverage (fun q : Equiv.Perm X => |gH v h q|^p) := by
    unfold cgRobustPermAverage
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  change (cgRobustPermAverage (fun q : Equiv.Perm X => |gH v h q|^p))^(1/p) ≤ ‖h‖
  calc
    _ ≤ (‖h‖^p)^(1/p) := Real.rpow_le_rpow Z V (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul (norm_nonneg _), one_div,mul_inv_cancel₀ pp.ne',Real.rpow_one]

end CondGeoVerif.Supplement

open MeasureTheory Set Metric
open scoped ENNReal

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- A finite collection of r-separated centers in a bounded ball has a
dimension-proportional logarithmic size bound, by disjoint smaller balls. -/
theorem cg_card_separated_ball (s : Finset E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y) :
    (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let d := Module.finrank ℝ E
  let c : ℝ≥0∞ := (volume : Measure E) (ball 0 1)
  have hc : 0 < c := measure_ball_pos volume _ (by norm_num)
  have hc' : c ≠ ∞ := measure_ball_ne_top
  have hb (x : E) {a : ℝ} (ha : 0 < a) :
      (volume : Measure E) (ball x a) = ENNReal.ofReal (a ^ d) * c :=
    Measure.addHaar_ball_of_pos volume x ha
  have hd : Set.PairwiseDisjoint (↑s : Set E) (fun x => ball x r) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    linarith [hsep x hx y hy hxy]
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball (0 : E) (R+r) := by
    intro y hy
    simp only [mem_iUnion, mem_ball] at hy ⊢
    obtain ⟨x, hx, hdist⟩ := hy
    have H := dist_triangle y x (0 : E)
    simp only [dist_zero_right] at H ⊢
    linarith [hs x hx, (show dist y (0 : E) = ‖y‖ from dist_zero_right y)]
  have heq : (volume : Measure E) (⋃ x ∈ s, ball x r) =
      (s.card : ℝ≥0∞) * (ENNReal.ofReal (r ^ d) * c) := by
    rw [measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)]
    simp_rw [hb _ hr]
    simp
  have hle := measure_mono (μ := (volume : Measure E)) hsub
  rw [heq, hb 0 (by linarith)] at hle
  have ht := ENNReal.toReal_mono (b := ENNReal.ofReal ((R+r)^d) * c)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc') hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (show 0 ≤ r^d by positivity),
    ENNReal.toReal_ofReal (show 0 ≤ (R+r)^d by positivity)] at ht
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc'
  have hu : (s.card : ℝ) * r^d ≤ (R+r)^d := by
    rw [← mul_assoc] at ht
    exact le_of_mul_le_mul_right ht hcR
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hr d)).mpr hu

/-- An internal finite net of a bounded set, with a volumetric size bound. -/
theorem cg_internal_net_of_bounded {A : Set E} {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hA : ∀ x ∈ A, ‖x‖ ≤ R) :
    ∃ s : Finset E, (↑s : Set E) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ s, dist x y ≤ 2*r) ∧
      (s.card : ℝ) ≤ ((R+r)/r) ^ Module.finrank ℝ E := by
  classical
  let Ok (s : Finset E) : Prop := (↑s : Set E) ⊆ A ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r ≤ dist x y
  let B : ℝ := ((R+r)/r) ^ Module.finrank ℝ E
  let P (n : ℕ) := ∃ s : Finset E, Ok s ∧ s.card = n
  have hsize {s : Finset E} (hs : Ok s) : (s.card : ℝ) ≤ B :=
    cg_card_separated_ball s hR hr (fun x hx => hA x (hs.1 hx)) hs.2
  have hsizeNat {s : Finset E} (hs : Ok s) : s.card ≤ ⌈B⌉₊ := by
    exact_mod_cast (hsize hs).trans (Nat.le_ceil B)
  have hzero : P 0 := ⟨∅, by simp [Ok], by simp⟩
  let N := Nat.findGreatest P ⌈B⌉₊
  obtain ⟨s, hs, hcard⟩ : P N := Nat.findGreatest_spec (Nat.zero_le _) hzero
  refine ⟨s, hs.1, ?_, hsize hs⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun H => (by linarith [h x H, dist_self x] : False)
  let t := insert x s
  have ht : Ok t := by
    refine ⟨?_, ?_⟩
    · intro z hz
      have hh : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      exact hh.elim (fun h => h ▸ hx) (fun hn => hs.1 hn)
    · intro y hy z hz hyz
      have hay : y = x ∨ y ∈ s := Finset.mem_insert.mp hy
      have haz : z = x ∨ z ∈ s := Finset.mem_insert.mp hz
      rcases hay with hyx | hys
      · rcases haz with hzx | hzs
        · exact (hyz (hyx.trans hzx.symm)).elim
        · rw [hyx]; exact (h z hzs).le
      · rcases haz with hzx | hzs
        · rw [hzx, dist_comm]; exact (h y hys).le
        · exact hs.2 y hys z hzs hyz
  have htc : t.card = N + 1 := by rw [show t = insert x s from rfl, Finset.card_insert_of_notMem hxs, hcard]
  have hmax := Nat.le_findGreatest (hsizeNat ht) (show P t.card from ⟨t, ht, rfl⟩)
  change t.card ≤ N at hmax
  omega

end

open Finset DoubleCorrRME Set Metric
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_gH_nonneg {N n d : ℕ} (v : Fin (N*n) → Vec d) (h : Vec d)
    (p : Equiv.Perm (Fin (N*n))) : 0≤gH v h p := by
  unfold gH
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem cg_robust_gH_smul {N n d : ℕ} (v : Fin (N*n) → Vec d) (t : ℝ) (h : Vec d)
    (p : Equiv.Perm (Fin (N*n))) : gH v (t • h) p = |t| * gH v h p := by
  unfold gH
  simp_rw [real_inner_smul_left,abs_mul,← Finset.mul_sum]
  ring

theorem cg_robust_gH_add {N n d : ℕ} (v : Fin (N*n) → Vec d) (h k : Vec d)
    (p : Equiv.Perm (Fin (N*n))) :
    gH v (h+k) p ≤ gH v h p + gH v k p := by
  unfold gH
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro i _
  rw [inner_add_left]
  exact abs_add_le _ _

noncomputable def cgRobustDirSup {N n d : ℕ} (v : Fin (N*n) → Vec d)
    (p : Equiv.Perm (Fin (N*n))) :=
  ⨆ u : Metric.sphere (0 : Vec d) 1, gH v (u : Vec d) p

theorem cg_robust_unit_norm_sphere {d : ℕ} :
    ∀ x : Vec d, x ∈ Metric.sphere (0:Vec d) 1 ↔ ‖x‖ = 1 :=
  fun x => by simp [Metric.mem_sphere,dist_zero_right]

theorem cg_robust_nonempty_sphere (d : ℕ) (D : 0 < d) :
    (Metric.sphere (0 : Vec d) 1).Nonempty := by
  let i : Fin d := ⟨0,D⟩
  exact ⟨EuclideanSpace.single i (1:ℝ),
    (cg_robust_unit_norm_sphere _).mpr (by simp)⟩

theorem cg_robust_gH_scaled_sup {N n d : ℕ} (v : Fin (N*n) → Vec d)
    (p : Equiv.Perm (Fin (N*n)))
    (upper : BddAbove (Set.range (fun u : Metric.sphere (0:Vec d) 1 =>
      gH v (u:Vec d) p))) (h : Vec d) :
    gH v h p ≤ ‖h‖*cgRobustDirSup v p := by
  by_cases Z : h=0
  · subst h
    simp [gH]
  have H : 0<‖h‖ := norm_pos_iff.mpr Z
  let u := ‖h‖⁻¹ • h
  have U : ‖u‖=1 := by
    rw [show u=‖h‖⁻¹ • h from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr H.le),inv_mul_cancel₀ H.ne']
  have le : gH v u p≤cgRobustDirSup v p :=
    le_ciSup upper ⟨u,(cg_robust_unit_norm_sphere _).mpr U⟩
  have E : h= ‖h‖ • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ H.ne',one_smul]
  conv_lhs => rw [E, cg_robust_gH_smul,abs_of_nonneg (norm_nonneg h)]
  exact mul_le_mul_of_nonneg_left le (norm_nonneg h)

set_option maxHeartbeats 1300000 in
theorem cg_robust_dir_sup_net {N n d : ℕ} (Np : 0 < N) (np : 0 < n) (dp : 0 < d)
    (v : Fin (N*n) → Vec d)
    (cov : ∀ u : Vec d,(1/((N:ℝ)*n))*(∑ k,(inner ℝ u (v k))^2)≤‖u‖^2) :
    ∃ S : Finset (Vec d), (↑S : Set (Vec d))⊆Metric.sphere 0 1 ∧ (S.card:ℝ)≤5^d ∧
      (∀ p,0≤cgRobustDirSup v p) ∧ (∀ p, ∃ z ∈ S, cgRobustDirSup v p≤2*gH v z p) := by
  classical
  let A := Metric.sphere (0 : Vec d) 1
  have NE : A.Nonempty := cg_robust_nonempty_sphere d dp
  letI : Nonempty A := NE.to_subtype
  obtain ⟨S,hS,hnet,hcard⟩ := cg_internal_net_of_bounded (A:=A) (R:=1) (r:=1/4) (by norm_num)
    (by norm_num) (fun u hu => ((cg_robust_unit_norm_sphere u).mp hu).le)
  have hc : (S.card:ℝ)≤5^d := by
    norm_num [finrank_euclideanSpace_fin] at hcard
    exact hcard
  have SN : S.Nonempty := by
    obtain ⟨u,hu⟩ := NE
    obtain ⟨z,hz,_⟩ := hnet u hu
    exact ⟨z,hz⟩
  have upper (p : Equiv.Perm (Fin (N*n))) :
      BddAbove (Set.range (fun u : A => gH v (u:Vec d) p)) := by
    refine ⟨1,?_⟩
    rintro a ⟨u,rfl⟩
    exact (cg_robust_batch_G_pointwise Np np v u (cov u) p).trans
      ((cg_robust_unit_norm_sphere _).mp u.property).le
  have nonneg (p : Equiv.Perm (Fin (N*n))) : 0≤cgRobustDirSup v p := by
    obtain ⟨u,hu⟩ := NE
    exact (cg_robust_gH_nonneg v u p).trans (le_ciSup (upper p) (⟨u,hu⟩ : A))
  refine ⟨S,hS,hc,nonneg,?_⟩
  intro p
  obtain ⟨z,hz,H⟩ := S.exists_max_image (fun u => gH v u p) SN
  refine ⟨z,hz,?_⟩
  have C : cgRobustDirSup v p ≤ gH v z p + (1/2:ℝ)*cgRobustDirSup v p := by
    apply ciSup_le
    intro u
    obtain ⟨w,hw,E⟩ := hnet u u.property
    have D : ‖(u:Vec d)-w‖ ≤ 1/2 := by rw [dist_eq_norm] at E; nlinarith
    have T := cg_robust_gH_add v w ((u:Vec d)-w) p
    have Q : w+((u:Vec d)-w)=u := by abel
    rw [Q] at T
    exact T.trans (add_le_add (H w hw) ((cg_robust_gH_scaled_sup v p (upper p) _).trans
      (mul_le_mul_of_nonneg_right D (nonneg p))))
  linarith

end CondGeoVerif.Supplement

open Finset DoubleCorrRME Set Metric
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Claim 4.7: fixed-direction concentration yields uniform directional
concentration. The finite net costs only its logarithmic cardinality. -/
theorem cg_robust_doublecorr_47 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → 1 ≤ d → ∀ v : Fin (N * n) → Vec d,
        ∑ k, v k = 0 →
        (∀ u : Vec d, (1 / ((N : ℝ) * n)) * ∑ k, (inner ℝ u (v k)) ^ 2 ≤ ‖u‖ ^ 2) →
        ∀ p : ℝ, 2 ≤ p →
          permLp (N * n) p (fun π => ⨆ u : Metric.sphere (0 : Vec d) 1, gH v (u : Vec d) π) ≤
            C * (1 / Real.sqrt n + Real.sqrt (((d : ℝ) + p) / ((N : ℝ) * n))) := by
  obtain ⟨C,Cp,fixed⟩ := cg_robust_doublecorr_46
  refine ⟨10*C,by positivity,?_⟩
  intro N n d Np np dp v center cov p hp
  set r := (d:ℝ)+p
  have P : 0 < p := by linarith
  have pr : p≤r := by dsimp [r]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  have rp : 0 < r := P.trans_le pr
  let B := C*(1/Real.sqrt (n:ℝ)+Real.sqrt (r/((N:ℝ)*n)))
  have B0 : 0≤B := by dsimp [B]; positivity
  obtain ⟨S,sub,card,f0,cover⟩ := cg_robust_dir_sup_net (show 0 < N by omega)
    (show 0 < n by omega) (show 0 < d by omega) v cov
  have dir (i : Vec d) (hi : i ∈ S) : cgRobustLp (gH v i) r≤B := by
    have H := fixed N n d Np np v center cov i r (hp.trans pr)
    have U : ‖i‖=1 := (cg_robust_unit_norm_sphere i).mp (sub hi)
    change permLp (N*n) r (gH v i) ≤ B
    simpa only [B,U,one_mul] using H
  have main := cg_robust_lp_finite_cover S (cgRobustDirSup v) (gH v) r 2 B rp (by norm_num)
    B0 f0 (fun i _ => cg_robust_gH_nonneg v i) cover dir
  have powcard : ((S.card:ℝ)^(1/r))≤5 := by
    have D : (d:ℝ)≤r := by dsimp [r]; linarith
    have upper : (S.card:ℝ)≤(5:ℝ)^r := card.trans (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) D)
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) upper (by positivity)).trans_eq
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤5),mul_one_div_cancel rp.ne',Real.rpow_one]
  change cgRobustLp (cgRobustDirSup v) p≤_
  apply (cg_robust_lp_mono_exponent _ p r P pr).trans
  apply main.trans
  calc
    _ ≤ 2*5*B := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left powcard (by norm_num)) B0
    _ = _ := by dsimp [B]; ring

end CondGeoVerif.Supplement
end ReplayedModule67

-- CGFollowupRobustLpTail
section ReplayedModule68
open Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_finite_fraction_tail_of_lp {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) (r B q : ℝ)
    (rp : 0 < r) (B0 : 0 ≤ B) (qp : 0 < q)
    (lp : (((Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i| ^ r) ^ (1 / r)) ≤ B)
    (hq : 1 ≤ q * Real.exp r) :
    1 - q ≤ ((Finset.univ.filter fun i => f i ≤ Real.exp 1 * B).card : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  let T := Real.exp 1 * B
  let bad := Finset.univ.filter fun i => T < f i
  let good := Finset.univ.filter fun i => f i ≤ T
  have K : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have S0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i| ^ r := by positivity
  have lp' : (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i| ^ r ≤ B ^ r := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg S0 _) lp rp.le
    rw [← Real.rpow_mul S0, one_div_mul_cancel rp.ne', Real.rpow_one] at H
    exact H
  have sumB : ∑ i, |f i| ^ r ≤ (Fintype.card ι : ℝ) * B ^ r := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using (div_le_iff₀ K).mp
      (show (∑ i, |f i| ^ r) / (Fintype.card ι : ℝ) ≤ B ^ r by
        simpa [div_eq_mul_inv, mul_comm] using lp')
  have ct : (good.card : ℝ) + (bad.card : ℝ) = Fintype.card ι := by
    exact_mod_cast (show good.card + bad.card = Fintype.card ι by
      simpa only [good,bad,not_le,card_univ] using
        (Finset.card_filter_add_card_filter_not (s:= (Finset.univ : Finset ι)) (fun i => f i ≤ T)))
  have bc : (bad.card : ℝ) ≤ q * Fintype.card ι := by
    by_cases hz : B = 0
    · have bs : bad = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hpos : 0 < f i := by
          simpa [bad,T,hz] using hi
        have hf : 0 < |f i| ^ r := Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') _
        have L : |f i| ^ r ≤ ∑ j : ι, |f j| ^ r :=
          Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ _)
        have U : ∑ j : ι, |f j| ^ r ≤ 0 := by
          simpa [hz, Real.zero_rpow rp.ne'] using sumB
        linarith
      rw [bs,Finset.card_empty,Nat.cast_zero]; positivity
    · have Bp : 0 < B := lt_of_le_of_ne B0 (Ne.symm hz)
      have Tp : 0 < T := by dsimp [T]; positivity
      have count : (bad.card : ℝ) * T ^ r ≤ ∑ i, |f i| ^ r := by
        calc
          _ = ∑ _i ∈ bad, T ^ r := by simp
          _ ≤ ∑ i ∈ bad, |f i| ^ r := by
            apply Finset.sum_le_sum
            intro i hi
            have h : T < f i := (Finset.mem_filter.mp hi).2
            exact Real.rpow_le_rpow Tp.le (h.le.trans (le_abs_self _)) rp.le
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      have tpow : T ^ r = Real.exp r * B ^ r := by
        rw [show T = Real.exp 1 * B by rfl,Real.mul_rpow (Real.exp_pos _).le B0,
            ← Real.exp_mul,one_mul]
      rw [tpow,← mul_assoc] at count
      have M : (bad.card : ℝ) * Real.exp r ≤ Fintype.card ι :=
        le_of_mul_le_mul_right (count.trans sumB) (Real.rpow_pos_of_pos Bp r)
      apply le_of_mul_le_mul_right _ (Real.exp_pos r)
      calc
        _ ≤ (Fintype.card ι : ℝ) := M
        _ = (Fintype.card ι : ℝ) * 1 := by ring
        _ ≤ (Fintype.card ι : ℝ) * (q * Real.exp r) := mul_le_mul_of_nonneg_left hq K.le
        _ = _ := by ring
  change _ ≤ (good.card : ℝ) / (Fintype.card ι : ℝ)
  rw [le_div_iff₀ K]
  linarith [ct,bc]


end CondGeoVerif.Supplement
end ReplayedModule68

-- CGFollowupRobustBatchScale
section ReplayedModule69
open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg45_robust_batch_smul {N n d : ℕ} (a : ℝ)
    (v : Fin (N*n) → Vec d) (p : Equiv.Perm (Fin (N*n))) (i : Fin N) :
    batchMean (fun j => a • v j) p i = a • batchMean v p i := by
  simp only [batchMean, ← Finset.smul_sum, smul_smul]
  rw [mul_comm]

theorem cg45_robust_gH_smul {N n d : ℕ} (a : ℝ) (ha : 0 ≤ a)
    (v : Fin (N*n) → Vec d) (u : Vec d) (p : Equiv.Perm (Fin (N*n))) :
    gH (fun j => a • v j) u p = a * gH v u p := by
  simp only [gH,cg45_robust_batch_smul,real_inner_smul_right,
    abs_mul,abs_of_nonneg ha,← Finset.mul_sum]
  ring

theorem cg45_robust_cov_normalize {N n d : ℕ} (κ : ℝ) (kp : 0 < κ)
    (v : Fin (N*n) → Vec d)
    (cov : ∀ u : Vec d, (1/((N:ℝ)*n))*∑ k,(inner ℝ u (v k))^2 ≤ κ*‖u‖^2)
    (u : Vec d) :
    (1/((N:ℝ)*n))*∑ k,(inner ℝ u ((Real.sqrt κ)⁻¹ • v k))^2 ≤ ‖u‖^2 := by
  have K : 0 < Real.sqrt κ := Real.sqrt_pos.2 kp
  simp only [real_inner_smul_right,mul_pow,← Finset.mul_sum]
  have A := mul_le_mul_of_nonneg_left (cov u) (sq_nonneg ((Real.sqrt κ)⁻¹))
  have E : ((Real.sqrt κ)⁻¹)^2*κ = 1 := by
    rw [inv_pow,Real.sq_sqrt kp.le,inv_mul_cancel₀ kp.ne']
  calc
    _ = ((Real.sqrt κ)⁻¹)^2 * ((1/((N:ℝ)*n))*∑ k,(inner ℝ u (v k))^2) := by ring
    _ ≤ _ := A.trans_eq (by rw [← mul_assoc,E,one_mul])

theorem cg45_robust_gH_zero_of_nonpos_cov {N n d : ℕ} (N0 : 0 < N) (n0 : 0 < n)
    (κ : ℝ) (kn : κ ≤ 0) (v : Fin (N*n) → Vec d)
    (cov : ∀ u : Vec d, (1/((N:ℝ)*n))*∑ k,(inner ℝ u (v k))^2 ≤ κ*‖u‖^2)
    (u : Vec d) (p : Equiv.Perm (Fin (N*n))) : gH v u p = 0 := by
  have P : 0 < (N:ℝ)*n := mul_pos (by exact_mod_cast N0) (by exact_mod_cast n0)
  have S : ∑ k,(inner ℝ u (v k))^2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (one_div_pos.mpr P)
    simpa using (cov u).trans (mul_nonpos_of_nonpos_of_nonneg kn (sq_nonneg _))
  have Z (k : Fin (N*n)) : inner ℝ u (v k) = 0 := by
    have H : (inner ℝ u (v k))^2 ≤ ∑ j,(inner ℝ u (v j))^2 :=
      single_le_sum (fun j _ => sq_nonneg (inner ℝ u (v j))) (mem_univ k)
    nlinarith [H.trans S]
  simp [gH,batchMean,real_inner_smul_right,inner_sum,Z]

end CondGeoVerif.Supplement
end ReplayedModule69

-- CGFollowupRobustDoubleCorr45
section ReplayedModule70
open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
open Classical in
theorem cg_robust_doublecorr_45 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → ∀ (κ : ℝ) (v : Fin (N * n) → Vec d),
        ∑ k, v k = 0 →
        (∀ u : Vec d, (1 / ((N : ℝ) * n)) * ∑ k, (inner ℝ u (v k)) ^ 2 ≤ κ * ‖u‖ ^ 2) →
        ∀ q : ℝ, 0 < q → q < 1 →
          1 - q ≤
            ((Finset.univ.filter fun π : Equiv.Perm (Fin (N * n)) =>
                ∀ u : Vec d, ‖u‖ = 1 →
                  ((N : ℝ))⁻¹ * ∑ i, |inner ℝ u (batchMean v π i)| ≤
                    C * (Real.sqrt κ * (1 / Real.sqrt n +
                      Real.sqrt (((d : ℝ) + Real.log (1 / q)) / ((N : ℝ) * n))))).card : ℝ) /
              (Fintype.card (Equiv.Perm (Fin (N * n))) : ℝ) := by
  classical
  obtain ⟨C,Cp,H⟩ := cg_robust_doublecorr_47
  refine ⟨2 * Real.exp 1 * C, by positivity, ?_⟩
  intro N n d Np np κ v center cov q qp qlt
  let I := Equiv.Perm (Fin (N*n))
  have N0 : 0 < N := by omega
  have n0 : 0 < n := by omega
  have M : 0 < (N:ℝ)*n := mul_pos (by exact_mod_cast N0) (by exact_mod_cast n0)
  have K : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let l := Real.log (1/q)
  have oneQ : 1 ≤ 1/q := by
    apply (le_div_iff₀ qp).2
    simpa using qlt.le
  have l0 : 0 ≤ l := Real.log_nonneg oneQ
  let W := 1/Real.sqrt (n:ℝ)+Real.sqrt (((d:ℝ)+l)/((N:ℝ)*n))
  have W0 : 0 ≤ W := by dsimp [W]; positivity
  let cap := (2 * Real.exp 1 * C) * (Real.sqrt κ * W)
  let Good := (Finset.univ : Finset I).filter fun π => ∀ u : Vec d, ‖u‖ = 1 → gH v u π ≤ cap
  change _ ≤ (Good.card : ℝ) / _
  have full (h : ∀ (π : I) (u : Vec d), ‖u‖ = 1 → gH v u π ≤ cap) :
      1-q ≤ (Good.card : ℝ) / (Fintype.card I : ℝ) := by
    have e : Good = Finset.univ := by
      ext π
      simp only [Good,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact h π
    rw [e,card_univ,div_self K.ne']; linarith
  by_cases dz : d = 0
  · apply full
    subst d
    intro π u hu
    have Z : u = 0 := by ext i; exact Fin.elim0 i
    simp [Z] at hu
  by_cases kp : 0 < κ
  · have dp : 1 ≤ d := by omega
    let a := Real.sqrt κ
    have ap : 0 < a := Real.sqrt_pos.2 kp
    let w : Fin (N*n) → Vec d := fun k => a⁻¹ • v k
    have wc : ∑ k,w k = 0 := by simp [w,← Finset.smul_sum,center]
    have wcv : ∀ u : Vec d, (1/((N:ℝ)*n))*∑ k,(inner ℝ u (w k))^2 ≤ ‖u‖^2 :=
      cg45_robust_cov_normalize κ kp v cov
    let r := 2+l
    have rp : 0 < r := by dsimp [r]; linarith
    have r2 : 2 ≤ r := by dsimp [r]; linarith
    have er : 1 ≤ q * Real.exp r := by
      have E : Real.exp l = 1/q := Real.exp_log (one_div_pos.mpr qp)
      dsimp [r]
      rw [Real.exp_add,E]
      have e : q * (Real.exp 2 * (1/q)) = Real.exp 2 := by field_simp
      rw [e]
      exact Real.one_le_exp (by norm_num)
    let B := C * (1/Real.sqrt (n:ℝ)+Real.sqrt (((d:ℝ)+r)/((N:ℝ)*n)))
    have B0 : 0 ≤ B := by dsimp [B]; positivity
    have Bd : B ≤ 2*C*W := by
      have D : 1 ≤ (d:ℝ) := by exact_mod_cast dp
      have Wd : ((d:ℝ)+r)/((N:ℝ)*n) ≤ 4*(((d:ℝ)+l)/((N:ℝ)*n)) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ M.le
        dsimp [r]; linarith
      have E := Real.sqrt_le_sqrt Wd
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ) = 2 by
         rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at E
      dsimp [B,W]
      have X : 0 ≤ 1/Real.sqrt (n:ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left E Cp.le, mul_nonneg Cp.le X]
    let f : I → ℝ := cgRobustDirSup w
    have L := H N n d Np np dp w wc wcv r r2
    change (((Fintype.card I : ℝ)⁻¹ * ∑ i, |f i| ^ r) ^ (1 / r)) ≤ B at L
    have Mark := cg_finite_fraction_tail_of_lp f r B q rp B0 qp L er
    obtain ⟨S,hS,hcard,f0,cover⟩ := cg_robust_dir_sup_net N0 n0 (by omega) w wcv
    let Small := (Finset.univ : Finset I).filter fun π => f π ≤ Real.exp 1 * B
    have inkl : Small ⊆ Good := by
      intro π hπ
      have h := (mem_filter.mp hπ).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro u hu
      have uS := (cg_robust_unit_norm_sphere u).mpr hu
      have upper : BddAbove (Set.range (fun z : Metric.sphere (0 : Vec d) 1 => gH w (z : Vec d) π)) := by
        refine ⟨1,?_⟩
        rintro z ⟨b,rfl⟩
        exact (cg_robust_batch_G_pointwise N0 n0 w b (wcv b) π).trans
          ((cg_robust_unit_norm_sphere _).mp b.property).le
      have U : gH w u π ≤ f π := le_ciSup upper ⟨u,uS⟩
      have V : (fun k => a • w k) = v := by
        funext k
        simp [w,smul_smul,mul_inv_cancel₀ ap.ne']
      rw [← V, cg45_robust_gH_smul a ap.le]
      have T := mul_le_mul_of_nonneg_left (U.trans h) ap.le
      apply T.trans
      dsimp [cap]
      calc
        _ ≤ a * (Real.exp 1 * (2*C*W)) := by gcongr
        _ = _ := by dsimp [a]; ring
    exact Mark.trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card inkl) K.le)
  · apply full
    intro π u hu
    rw [cg45_robust_gH_zero_of_nonpos_cov N0 n0 κ (le_of_not_gt kp) v cov]
    dsimp [cap]; positivity

end CondGeoVerif.Supplement
end ReplayedModule70

-- CGFollowupRobustPooledMoments
section ReplayedModule71
open Finset DoubleCorrRME
open scoped BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

theorem cg_robust_sq_center_le {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (c : ℝ) (hc : (Fintype.card ι : ℝ) * c = ∑ i, x i) :
    ∑ i, (x i - c)^2 ≤ ∑ i, (x i)^2 := by
  classical
  calc
    _ = ∑ i, ((x i)^2 - (2*c)*x i + c^2) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i, (x i)^2) - (2*c)*(∑ i, x i) + (Fintype.card ι : ℝ)*c^2 := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      rw [← hc]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) (sq_nonneg c)]

theorem cg_robust_momentOn_re_test {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (I : Finset ι) (μ u : Vec d) :
    inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z I μ) u) =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, (inner ℝ u (z i - μ))^2 := by
  simp only [momentOn,map_smul,map_sum,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    real_inner_smul_right,inner_sum,cg_robust_outer_inner,pow_two]

theorem cg_robust_stable_full_second {ι : Type*} {d : ℕ}
    (z : ι → Vec d) (I : Finset ι) (μ : Vec d) (e Δ : ℝ)
    (Ipos : I.Nonempty) (ep : 0 ≤ e)
    (S : IsStable z I e Δ μ 1) (u : Vec d) :
    (I.card : ℝ)⁻¹ * ∑ i ∈ I, (inner ℝ u (z i - μ))^2 ≤
      (1+Δ^2/e) * ‖u‖^2 := by
  have B : (1-e)*(I.card : ℝ) ≤ I.card := by
    nlinarith [mul_nonneg ep (Nat.cast_nonneg (α:=ℝ) I.card)]
  have Sc := (S I (Subset.rfl) Ipos B).2
  let L : Vec d →L[ℝ] Vec d := Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z I μ - 1)
  have Ln : ‖L‖ ≤ Δ^2/e := Sc
  have hL : inner ℝ u (L u) ≤ (Δ^2/e)*‖u‖^2 := by
    calc
      _ ≤ ‖u‖*‖L u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖*(‖L‖*‖u‖) := mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg _)
      _ = ‖L‖*‖u‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right Ln (sq_nonneg _)
  have E : L u = Matrix.toEuclideanCLM (𝕜 := ℝ) (momentOn z I μ) u - u := by
    simp [L,map_sub,map_one,ContinuousLinearMap.one_def]
  rw [E,inner_sub_right,cg_robust_momentOn_re_test,real_inner_self_eq_norm_sq] at hL
  linarith

open Classical in
theorem cg_robust_pooled_centered_truncation {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} (z : ι → Vec d) (I : Finset ι) (μ : Vec d) (e Δ : ℝ)
    (Ipos : I.Nonempty) (ep : 0 ≤ e)
    (S : IsStable z I e Δ μ 1) :
    let t := fun k => if k ∈ I then z k else μ
    let a := (Fintype.card ι : ℝ)⁻¹ • ∑ k, t k
    (∑ k, (t k-a) = 0) ∧
    ∀ u : Vec d, (Fintype.card ι : ℝ)⁻¹ * ∑ k, (inner ℝ u (t k-a))^2 ≤
      (1+Δ^2/e)*‖u‖^2 := by
  classical
  dsimp only
  let t := fun k => if k ∈ I then z k else μ
  let a := (Fintype.card ι : ℝ)⁻¹ • ∑ k, t k
  change (∑ k, (t k-a) = 0) ∧ ∀ u : Vec d, _ 
  have C : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have Ci : 0 < (I.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr Ipos)
  have center : ∑ k, (t k-a) = 0 := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,a]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ C.ne',one_smul,sub_self]
  refine ⟨center,?_⟩
  intro u
  let x := fun k => inner ℝ u (t k-μ)
  let c := inner ℝ u (a-μ)
  have xc : ∀ k, x k - c = inner ℝ u (t k-a) := by
    intro k; dsimp [x,c]; simp [inner_sub_right]
  have hc : (Fintype.card ι : ℝ)*c = ∑ k,x k := by
    simp only [c,x,inner_sub_right,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,a,real_inner_smul_right,inner_sum]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ C.ne',one_mul]
  have X := cg_robust_sq_center_le x c hc
  simp only [xc] at X
  have X0 : (∑ k,x k^2) = ∑ k ∈ I,(inner ℝ u (z k-μ))^2 := by
    simp only [x,t,ite_sub,sub_self]
    simp_rw [apply_ite (inner ℝ u),inner_zero_right,ite_pow,zero_pow (by decide : (2:ℕ)≠0)]
    rw [← Finset.sum_filter]
    congr 1; ext k; simp
  rw [X0] at X
  have B0 : 0 ≤ (1+Δ^2/e)*‖u‖^2 := by positivity
  have L := cg_robust_stable_full_second z I μ e Δ Ipos ep S u
  have Ic : (I.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ I
  rw [inv_mul_eq_div,div_le_iff₀ Ci] at L
  rw [inv_mul_eq_div,div_le_iff₀ C]
  exact X.trans (L.trans (mul_le_mul_of_nonneg_left Ic B0))

end CondGeoVerif.Supplement
end ReplayedModule71

-- CGFollowupRobustStableTransport
section ReplayedModule72
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_robust_meanOn_map {ι η : Type*} {d : ℕ} (f : ι ↪ η)
    (z : η → Vec d) (T : Finset ι) :
    meanOn z (T.map f) = meanOn (z ∘ f) T := by
  simp [meanOn,Finset.sum_map,Function.comp_def]

theorem cg_robust_momentOn_map {ι η : Type*} {d : ℕ} (f : ι ↪ η)
    (z : η → Vec d) (T : Finset ι) (μ : Vec d) :
    momentOn z (T.map f) μ = momentOn (z ∘ f) T μ := by
  simp [momentOn,Finset.sum_map,Function.comp_def]

theorem cg_robust_stable_reindex {ι η : Type*} {d : ℕ} (e : ι ≃ η)
    (z : η → Vec d) (I : Finset η) (ε Δ : ℝ) (μ : Vec d)
    (Mbase : Matrix (Fin d) (Fin d) ℝ)
    (S : IsStable z I ε Δ μ Mbase) :
    IsStable (z ∘ e) (I.map e.symm.toEmbedding) ε Δ μ Mbase := by
  classical
  intro T Ht Hpos Hc
  have E : (I.map e.symm.toEmbedding).map e.toEmbedding = I := by
    ext x; simp [Finset.mem_map,Equiv.eq_symm_apply]
  have sub : T.map e.toEmbedding ⊆ I := by
    have H := (Finset.map_subset_map (f:=e.toEmbedding)).mpr Ht
    rwa [E] at H
  have pos : (T.map e.toEmbedding).Nonempty := Hpos.map
  have cs : (1-ε)*(I.card : ℝ) ≤ (T.map e.toEmbedding).card := by simpa using Hc
  have F := S (T.map e.toEmbedding) sub pos cs
  simpa only [cg_robust_meanOn_map,cg_robust_momentOn_map,Equiv.coe_toEmbedding] using F

open Classical in
/-- Truncation commutes with pulling back a finite index set. -/
theorem cg_robust_truncation_reindex {ι η : Type*} {d : ℕ} (e : ι ≃ η)
    (z : η → Vec d) (I : Finset η) (μ : Vec d) (i : ι) :
    (if i ∈ I.map e.symm.toEmbedding then z (e i) else μ) =
      (if e i ∈ I then z (e i) else μ) := by
  classical
  have H : i ∈ I.map e.symm.toEmbedding ↔ e i ∈ I := by
    simp [Finset.mem_map,Equiv.eq_symm_apply,eq_comm (a:=i)]
  rw [if_congr H rfl rfl]

end CondGeoVerif.Supplement
end ReplayedModule72

-- CGFollowupRobustPooledPermutation
section ReplayedModule73
open DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

noncomputable def cgRobustCut {ι : Type*} {d : ℕ} (z : ι → Vec d) (I : Finset ι) (μ : Vec d) : ι → Vec d :=
  open Classical in fun k => if k ∈ I then z k else μ

def cgRobustBatchEquiv (N n : ℕ) (π : Equiv.Perm (Fin (N*n))) :
    Fin N × Fin n ≃ Fin (N*n) := finProdFinEquiv.trans π

def cgRobustPermutedBatch {N n : ℕ} {X : Type*} (y : Fin (N*n) → X)
    (π : Equiv.Perm (Fin (N*n))) : Fin N → Fin n → X :=
  fun i j => y (cgRobustBatchEquiv N n π (i,j))

def cgRobustPermutedSet {N n : ℕ} (I : Finset (Fin (N*n)))
    (π : Equiv.Perm (Fin (N*n))) : Finset (Fin N × Fin n) :=
  I.map (cgRobustBatchEquiv N n π).symm.toEmbedding

theorem cg_robust_ztr_permuted {N n d : ℕ} (y : Fin (N*n) → Vec d)
    (I : Finset (Fin (N*n))) (μ : Vec d) (π : Equiv.Perm (Fin (N*n))) (i : Fin N) (j : Fin n) :
    ztr (cgRobustPermutedBatch y π) (cgRobustPermutedSet I π) μ i j =
      cgRobustCut y I μ (π (finProdFinEquiv (i,j))) := by
  classical
  have H : (i,j) ∈ cgRobustPermutedSet I π ↔ π (finProdFinEquiv (i,j)) ∈ I := by
    change (i,j) ∈ I.map (cgRobustBatchEquiv N n π).symm.toEmbedding ↔
      cgRobustBatchEquiv N n π (i,j) ∈ I
    simp
  by_cases Z : (i,j) ∈ cgRobustPermutedSet I π
  · simp [ztr,cgRobustPermutedBatch,cgRobustCut,cgRobustBatchEquiv,Z,H.mp Z]
  · have Z' := mt H.mpr Z
    simp [ztr,cgRobustPermutedBatch,cgRobustCut,cgRobustBatchEquiv,Z,Z']

theorem cg_robust_ztrMean_permuted {N n d : ℕ} (y : Fin (N*n) → Vec d)
    (I : Finset (Fin (N*n))) (μ : Vec d) (π : Equiv.Perm (Fin (N*n))) :
    ztrMean (cgRobustPermutedBatch y π) (cgRobustPermutedSet I π) μ =
      ((N:ℝ)*n)⁻¹ • ∑ k, cgRobustCut y I μ k := by
  unfold ztrMean ztrBatch
  simp only [cg_robust_ztr_permuted,← Finset.smul_sum,smul_smul,← mul_inv]
  congr 1
  calc
    _ = ∑ p : Fin N × Fin n, cgRobustCut y I μ (cgRobustBatchEquiv N n π p) := by
      exact (Fintype.sum_prod_type (fun p : Fin N × Fin n =>
        cgRobustCut y I μ (cgRobustBatchEquiv N n π p))).symm
    _ = _ := Equiv.sum_comp (cgRobustBatchEquiv N n π) (cgRobustCut y I μ)

theorem cg_robust_batchMean_sub_const {N n d : ℕ} (np : 0 < n)
    (y : Fin (N*n) → Vec d) (a : Vec d)
    (π : Equiv.Perm (Fin (N*n))) (i : Fin N) :
    batchMean (fun k => y k - a) π i = batchMean y π i - a := by
  have C : (n : ℝ) ≠ 0 := by exact_mod_cast np.ne'
  simp only [batchMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ C,one_smul]

theorem cg_robust_ztrBatch_permuted_center {N n d : ℕ} (np : 0 < n)
    (y : Fin (N*n) → Vec d) (I : Finset (Fin (N*n))) (μ : Vec d)
    (π : Equiv.Perm (Fin (N*n))) (i : Fin N) :
    ztrBatch (cgRobustPermutedBatch y π) (cgRobustPermutedSet I π) μ i -
      ztrMean (cgRobustPermutedBatch y π) (cgRobustPermutedSet I π) μ =
      batchMean (fun k => cgRobustCut y I μ k - ((N:ℝ)*n)⁻¹ • ∑ l, cgRobustCut y I μ l) π i := by
  rw [cg_robust_batchMean_sub_const np,cg_robust_ztrMean_permuted]
  simp only [ztrBatch,batchMean,cg_robust_ztr_permuted]

end CondGeoVerif.Supplement
end ReplayedModule73

-- CGFollowupRobustStableMeasurable
section ReplayedModule74
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

local instance matrixMeas (d : ℕ) : MeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

local instance matrixBorel (d : ℕ) : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := by
  change BorelSpace (Fin d → Fin d → ℝ)
  infer_instance

local instance matrixAdd (d : ℕ) : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))

local instance matrixSub (d : ℕ) : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))

local instance matrixSmul (d : ℕ) : MeasurableSMul₂ ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSMul₂ ℝ (Fin d → Fin d → ℝ))

theorem cg_robust_opNorm_continuous (d : ℕ) :
    Continuous (HighDimProb.QuadraticForms.opNorm (n:=d)) := by
  unfold HighDimProb.QuadraticForms.opNorm
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n:=Fin d)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).norm

theorem cg_robust_outer_continuous (d : ℕ) : Continuous (outer (d:=d)) := by
  unfold outer Matrix.vecMulVec
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j))

theorem cg_robust_stability_event_measurable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {d : ℕ} (x : Ω → ι → Vec d) (xm : ∀ i, Measurable (fun z => x z i))
    (I : Finset ι) (ε Δ : ℝ) (μ : Ω → Vec d) (μm : Measurable μ)
    (Mbase : Matrix (Fin d) (Fin d) ℝ) :
    MeasurableSet {z | IsStable (x z) I ε Δ (μ z) Mbase} := by
  classical
  have em (T : Finset ι) : Measurable (fun z => meanOn (x z) T) := by
    unfold meanOn
    exact (measurable_const (a := (T.card : ℝ)⁻¹)).smul (Finset.measurable_sum T fun i _ => xm i)
  have mm (T : Finset ι) : Measurable (fun z => momentOn (x z) T (μ z)) := by
    unfold momentOn
    exact (measurable_const (a := (T.card : ℝ)⁻¹)).smul (Finset.measurable_sum T fun i _ =>
      (cg_robust_outer_continuous d).measurable.comp ((xm i).sub μm))
  let H (T : Finset ι) : Set Ω := {z | ‖meanOn (x z) T - μ z‖ ≤ Δ ∧
    HighDimProb.QuadraticForms.opNorm (momentOn (x z) T (μ z) - Mbase) ≤ Δ^2/ε}
  have HM T : MeasurableSet (H T) := (measurableSet_le ((em T).sub μm).norm measurable_const).inter
    (measurableSet_le ((cg_robust_opNorm_continuous d).measurable.comp ((mm T).sub_const Mbase))
      measurable_const)
  let J := {T : Finset ι // T ⊆ I ∧ T.Nonempty ∧ (1-ε)*(I.card:ℝ) ≤ T.card}
  have Eq : {z | IsStable (x z) I ε Δ (μ z) Mbase} = ⋂ T : J, H T.1 := by
    ext z
    constructor
    · intro hz
      exact Set.mem_iInter.mpr (fun T => hz T.1 T.2.1 T.2.2.1 T.2.2.2)
    · intro hz T hT hn hs
      exact Set.mem_iInter.mp hz ⟨T, hT, hn, hs⟩
  rw [Eq]
  exact MeasurableSet.iInter (fun T => HM T.1)

theorem cg_robust_ztr_measurable {N n d : ℕ} (I : Finset (Fin N × Fin n)) (μ : Vec d)
    (i : Fin N) (j : Fin n) :
    Measurable (fun z : Fin N → Fin n → Vec d => ztr z I μ i j) := by
  classical
  by_cases H : (i,j) ∈ I
  · simpa only [ztr,if_pos H,Function.comp_def] using
      (measurable_pi_apply j).comp (measurable_pi_apply i :
        Measurable (fun z : Fin N → Fin n → Vec d => z i))
  · simpa only [ztr,if_neg H] using
      (measurable_const : Measurable (fun _ : Fin N → Fin n → Vec d => μ))

theorem cg_robust_ztr_batch_measurable {N n d : ℕ} (I : Finset (Fin N × Fin n)) (μ : Vec d)
    (i : Fin N) :
    Measurable (fun z : Fin N → Fin n → Vec d => ztrBatch z I μ i) := by
  unfold ztrBatch
  exact (measurable_const (a := (n : ℝ)⁻¹)).smul (Finset.measurable_sum _ fun j _ => cg_robust_ztr_measurable I μ i j)

theorem cg_robust_ztr_mean_measurable {N n d : ℕ} (I : Finset (Fin N × Fin n)) (μ : Vec d) :
    Measurable (fun z : Fin N → Fin n → Vec d => ztrMean z I μ) := by
  unfold ztrMean
  exact (measurable_const (a := (N : ℝ)⁻¹)).smul (Finset.measurable_sum _ fun i _ => cg_robust_ztr_batch_measurable I μ i)

end CondGeoVerif.Supplement
end ReplayedModule74

-- CGFollowupRobustReferenceEvent
section ReplayedModule75
open MeasureTheory DoubleCorrRME Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

def cgRobustReferenceEvent (N n d : ℕ) (e Δ γ R Lshift : ℝ) (μ : Vec d) :
    Set (Fin N → Fin n → Vec d) :=
  {z | ∃ I : Finset (Fin N × Fin n),
    (1-e)*((N:ℝ)*n) ≤ I.card ∧
    IsStable (fun k : Fin N × Fin n => z k.1 k.2) I e Δ μ 1 ∧
    ∃ J : Finset (Fin N), (1-γ)*(N:ℝ) ≤ J.card ∧
      IsStable (ztrBatch z I μ) J γ R (ztrMean z I μ)
        (Lshift • (1 : Matrix (Fin d) (Fin d) ℝ))}

theorem cg_robust_reference_event_measurable (N n d : ℕ) (e Δ γ R Lshift : ℝ) (μ : Vec d) :
    MeasurableSet (cgRobustReferenceEvent N n d e Δ γ R Lshift μ) := by
  classical
  let A := {I : Finset (Fin N × Fin n) // (1-e)*((N:ℝ)*n) ≤ I.card}
  let B := {J : Finset (Fin N) // (1-γ)*(N:ℝ) ≤ J.card}
  let X (I : A) : Set (Fin N → Fin n → Vec d) :=
    {z | IsStable (fun k : Fin N × Fin n => z k.1 k.2) I.1 e Δ μ 1}
  let Y (I : A) (J : B) : Set (Fin N → Fin n → Vec d) :=
    {z | IsStable (ztrBatch z I.1 μ) J.1 γ R (ztrMean z I.1 μ)
      (Lshift • (1 : Matrix (Fin d) (Fin d) ℝ))}
  have XM (I : A) : MeasurableSet (X I) := by
    exact cg_robust_stability_event_measurable _
      (fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
      I.1 e Δ _ measurable_const _
  have YM (I : A) (J : B) : MeasurableSet (Y I J) :=
    cg_robust_stability_event_measurable _ (cg_robust_ztr_batch_measurable I.1 μ)
      J.1 γ R _ (cg_robust_ztr_mean_measurable I.1 μ) _
  have H : cgRobustReferenceEvent N n d e Δ γ R Lshift μ = ⋃ I : A, (X I ∩ ⋃ J : B, Y I J) := by
    ext z
    constructor
    · rintro ⟨I,ic,is,J,jc,js⟩
      exact Set.mem_iUnion.mpr ⟨⟨I,ic⟩,is,Set.mem_iUnion.mpr ⟨⟨J,jc⟩,js⟩⟩
    · intro hz
      obtain ⟨I,si,sj⟩ := Set.mem_iUnion.mp hz
      obtain ⟨J,j⟩ := Set.mem_iUnion.mp sj
      exact ⟨I.1,I.2,si,J.1,J.2,j⟩
  rw [H]
  exact MeasurableSet.iUnion (fun I => (XM I).inter (MeasurableSet.iUnion (YM I)))

end CondGeoVerif.Supplement
end ReplayedModule75

-- CGFollowupRobustReshuffleMeasure
section ReplayedModule76
open MeasureTheory Finset
open scoped ENNReal BigOperators
namespace CondGeoVerif.Supplement

open Classical in
/-- Finite reshuffling transfer without making a measurable choice of any
witnesses used to bound the number of good reshuffles. -/
theorem cg_finite_reshuffle_measure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω)
    (F : ι → Ω → Ω) (pres : ∀ i, MeasurePreserving (F i) μ μ)
    (A B : Set Ω) (Am : MeasurableSet A) (Bm : MeasurableSet B) (c : ℝ≥0∞)
    (h : ∀ x ∈ A, c * (Fintype.card ι : ℝ≥0∞) ≤
      ((Finset.univ.filter fun i => F i x ∈ B).card : ℝ≥0∞)) :
    c * μ A ≤ μ B := by
  classical
  let k := (Fintype.card ι : ℝ≥0∞)
  let f (i : ι) (x : Ω) : ℝ≥0∞ := B.indicator (fun _ => 1) (F i x)
  have fmeas i : Measurable (f i) := (measurable_const.indicator Bm).comp (pres i).measurable
  have intf (i : ι) : (∫⁻ x, f i x ∂μ) = μ B := by
    change (∫⁻ x, B.indicator (fun _ => 1) (F i x) ∂μ) = μ B
    rw [(pres i).lintegral_comp (measurable_const.indicator Bm)]
    simp [lintegral_indicator_const Bm]
  have point : ∀ x, A.indicator (fun _ => c*k) x ≤ ∑ i, f i x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have E : (∑ i, f i x) = ((Finset.univ.filter fun i => F i x ∈ B).card : ℝ≥0∞) := by
        simp only [f,Set.indicator_apply]
        rw [← Finset.sum_filter]
        simp
      rw [E]
      exact h x hx
    · simp [Set.indicator_of_notMem hx]
  have L := lintegral_mono point (μ := μ)
  rw [lintegral_indicator_const Am] at L
  have S : (∫⁻ x, ∑ i, f i x ∂μ) = k * μ B := by
    rw [lintegral_finsetSum _ (fun i _ => fmeas i)]
    simp only [intf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,k]
  rw [S] at L
  have kz : k ≠ 0 := by
    change (Fintype.card ι : ℝ≥0∞) ≠ 0
    exact_mod_cast (show Fintype.card ι ≠ 0 from Fintype.card_ne_zero)
  have kf : k ≠ ⊤ := ENNReal.natCast_ne_top _
  have K : k * (c * μ A) ≤ k * μ B := by
    simpa [mul_assoc,mul_left_comm,mul_comm] using L
  exact (ENNReal.mul_le_mul_iff_right kz kf).mp K

end CondGeoVerif.Supplement
end ReplayedModule76

-- CGFollowupRobustProductLaw
section ReplayedModule77
open MeasureTheory Finset
open scoped BigOperators
namespace CondGeoVerif.Supplement

theorem cg_independent_law_uncurry {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X).symm
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => P)
      (Measure.pi fun _ : ι × κ => P) := by
  classical
  let e := (MeasurableEquiv.curry ι κ X).symm
  refine ⟨e.measurable,?_⟩
  symm
  apply Measure.pi_eq
  intro s sm
  have B : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.pi Set.countable_univ (fun j _ => sm j)
  rw [Measure.map_apply e.measurable B]
  have E : e ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : ι => Set.univ.pi (fun j : κ => s (i,j))) := by
    ext z
    constructor
    · intro hz
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies] at hz ⊢
      exact fun i j => hz (i,j)
    · intro hz
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies] at hz ⊢
      exact fun a => hz a.1 a.2
  rw [E,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  simpa only [Finset.univ_product_univ] using
    (Finset.prod_product (univ : Finset ι) (univ : Finset κ) (fun k => P (s k))).symm

theorem cg_independent_law_relabel {ι η X : Type*} [Fintype ι] [Fintype η]
    [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (e : η ≃ ι) :
    MeasurePreserving (fun z : ι → X => fun i : η => z (e i))
      (Measure.pi fun _ : ι => P) (Measure.pi fun _ : η => P) := by
  have E : (⇑(MeasurableEquiv.piCongrLeft (fun _ : η => X) e.symm)) =
      (fun z : ι → X => fun i : η => z (e i)) := by
    funext z i
    have H := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : η => X) e.symm z (e i)
    simpa using H
  rw [← E]
  exact measurePreserving_piCongrLeft (fun _ : η => P) e.symm


end CondGeoVerif.Supplement
end ReplayedModule77

-- CGFollowupRobustTwoReferences
section ReplayedModule78
open MeasureTheory DoubleCorrRME Finset
open scoped ENNReal BigOperators RealInnerProductSpace
namespace CondGeoVerif.Supplement

set_option maxHeartbeats 1500000 in
/-- Conditional form of the two-reference guarantee. The remaining statistical
input is the pooled-sample stable subset, at confidence 1 - δ/2. -/
theorem cg_robust_two_references_of_pooled :
    ∃ Cρ : ℝ, 0 < Cρ ∧ ∃ CS : ℝ, 0 < CS ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → ∀ e Δ ε δ : ℝ,
      0 ≤ e → e < 1 → 0 < ε → ε < 1 → 0 < δ → δ < 1 / 10 →
      ∀ (P : Measure (Vec d)) [IsProbabilityMeasure P] (μ : Vec d),
        ∀ A : Set (Fin (N*n) → Vec d), MeasurableSet A →
        ENNReal.ofReal (1-δ/2) ≤ (Measure.pi fun _ : Fin (N*n) => P) A →
        (∀ y ∈ A, ∃ I : Finset (Fin (N*n)), (1-e)*((N:ℝ)*n) ≤ I.card ∧
          IsStable y I e Δ μ 1) →
        let ρ := rhoP Cρ (kappaP e Δ) N n d δ
        ∃ B : Set (Fin N → Fin n → Vec d), MeasurableSet B ∧
          ENNReal.ofReal (1-δ) ≤ cleanLaw N n P B ∧
          ∀ z ∈ B, z ∈ cgRobustReferenceEvent N n d e Δ (ε/4) (CS*ρ) (lambdaP ρ ε) μ := by
  classical
  obtain ⟨Cρ,ρp,Markov⟩ := cg_robust_doublecorr_45
  obtain ⟨CS,CSp,Trim⟩ := cg_robust_stable_batches
  refine ⟨Cρ,ρp,CS,CSp,?_⟩
  intro N n d Np np e Δ ε δ e0 e1 εp ε1 δp δ1 P hP μ A Am AP pooled
  let q := δ/2
  have qp : 0 < q := by dsimp [q]; positivity
  have q1 : q < 1 := by dsimp [q]; linarith
  have γp : 0 < ε/4 := by positivity
  have γ1 : ε/4 < 1/2 := by linarith
  let κ := kappaP e Δ
  let ρ := rhoP Cρ κ N n d δ
  have κ0 : 0 ≤ κ := by dsimp [κ,kappaP]; positivity
  have L0 : 0 ≤ Lδ δ := by
    unfold Lδ
    apply Real.log_nonneg
    apply (le_div_iff₀ δp).mpr
    linarith
  have ρ0 : 0 ≤ ρ := by dsimp [ρ,rhoP]; positivity
  have Lshift : |lambdaP ρ ε| ≤ ρ^2/(ε/4) := by
    rw [lambdaP,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) γp (by linarith)
  let Y := Fin (N*n) → Vec d
  let Z := Fin N → Fin n → Vec d
  let F : Y → Z := fun y => cgRobustPermutedBatch y 1
  let Q : Measure Y := Measure.pi fun _ => P
  have Fp : MeasurePreserving F Q (cleanLaw N n P) := by
    have H₁ := cg_independent_law_relabel P (finProdFinEquiv : (Fin N × Fin n) ≃ Fin (N*n))
    have H₂ := (cg_independent_law_uncurry (ι:=Fin N) (κ:=Fin n) P).symm
    exact H₂.comp H₁
  let B := cgRobustReferenceEvent N n d e Δ (ε/4) (CS*ρ) (lambdaP ρ ε) μ
  have BM : MeasurableSet B := cg_robust_reference_event_measurable N n d e Δ (ε/4) (CS*ρ) (lambdaP ρ ε) μ 
  let V := F ⁻¹' B
  have VM : MeasurableSet V := BM.preimage Fp.measurable
  let ran : Equiv.Perm (Fin (N*n)) → Y → Y := fun π y => y ∘ π
  have ranP π : MeasurePreserving (ran π) Q Q := cg_independent_law_relabel P π
  have γcard : 0 < (Fintype.card (Equiv.Perm (Fin (N*n))) : ℝ) :=
    by exact_mod_cast Fintype.card_pos
  have Mnat : 0 < N*n := by positivity
  have M : 0 < (N:ℝ)*n := by exact_mod_cast Mnat
  letI : Nonempty (Fin (N*n)) := ⟨⟨0,Mnat⟩⟩
  have reshuffle y (hy : y ∈ A) :
      ENNReal.ofReal (1-q) * (Fintype.card (Equiv.Perm (Fin (N*n))) : ℝ≥0∞) ≤
        ((Finset.univ.filter fun π => ran π y ∈ V).card : ℝ≥0∞) := by
    obtain ⟨I,ic,is⟩ := pooled y hy
    have Ip : I.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast (mul_pos (sub_pos.mpr e1) M).trans_le ic
    let t := cgRobustCut y I μ
    let a := ((N:ℝ)*n)⁻¹ • ∑ k, t k
    let v := fun k => t k-a
    have C := cg_robust_pooled_centered_truncation y I μ e Δ Ip e0 is
    have a1 : (Fintype.card (Fin (N*n)) : ℝ) = (N:ℝ)*n := by simp
    simp only [a1] at C
    have Kcov : ∀ u : Vec d, (1/((N:ℝ)*n))*∑ k,(inner ℝ u (v k))^2 ≤ κ*‖u‖^2 := by
      intro u
      simpa only [one_div,v,a,t,cgRobustCut,κ,kappaP] using C.2 u
    let G := (Finset.univ : Finset (Equiv.Perm (Fin (N*n)))).filter fun π =>
      ∀ u : Vec d, ‖u‖ = 1 → gH v u π ≤ ρ
    have Cg : (1-q) ≤ (G.card : ℝ) / (Fintype.card (Equiv.Perm (Fin (N*n))) : ℝ) := by
      have E : 1/q = 2/δ := by dsimp [q]; field_simp
      simpa only [G,gH,ρ,rhoP,Lδ,E,← mul_assoc] using Markov N n d Np np κ v C.1 Kcov q qp q1
    have sub : G ⊆ Finset.univ.filter (fun π => ran π y ∈ V) := by
      intro π hp
      have h := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
      change F (ran π y) ∈ B
      have Zp : F (ran π y) = cgRobustPermutedBatch y π := by
        funext i j
        simp [F,ran,cgRobustPermutedBatch,cgRobustBatchEquiv]
      rw [Zp]
      let J₀ := cgRobustPermutedSet I π
      have jis : IsStable
          (fun k : Fin N × Fin n => cgRobustPermutedBatch y π k.1 k.2)
          J₀ e Δ μ 1 := by
        simpa only [J₀,cgRobustPermutedSet,cgRobustPermutedBatch,Function.comp_def,Prod.mk.eta] using
          cg_robust_stable_reindex (cgRobustBatchEquiv N n π) y I e Δ μ 1 is
      have jc : (1-e)*((N:ℝ)*n) ≤ J₀.card := by simpa [J₀,cgRobustPermutedSet] using ic
      refine ⟨J₀,jc,jis,?_⟩
      apply Trim N d Np _ _ ρ ρ0 _ (ε/4) _ γp γ1 Lshift
      intro u hu
      simpa only [J₀,cg_robust_ztrBatch_permuted_center (show 0 < n by omega),gH,v,a,t] using h u hu
    have dd := le_trans ((le_div_iff₀ γcard).mp Cg)
      (show (G.card : ℝ) ≤ ((Finset.univ.filter fun π => ran π y ∈ V).card : ℝ) by
        exact_mod_cast Finset.card_le_card sub)
    simpa only [ENNReal.ofReal_mul (sub_nonneg.mpr q1.le),ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal dd
  have mix := cg_finite_reshuffle_measure Q ran ranP A V Am VM (ENNReal.ofReal (1-q)) reshuffle
  have VB : Q V = cleanLaw N n P B := by exact Fp.measure_preimage BM.nullMeasurableSet
  rw [VB] at mix
  refine ⟨B,BM,?_ ,fun _ h => h⟩
  calc
    _ ≤ ENNReal.ofReal ((1-q)*(1-q)) := ENNReal.ofReal_le_ofReal (by dsimp [q]; nlinarith [sq_nonneg δ])
    _ = ENNReal.ofReal (1-q)*ENNReal.ofReal (1-q) := ENNReal.ofReal_mul (sub_nonneg.mpr q1.le)
    _ ≤ _ := (mul_le_mul_right AP _).trans mix

end CondGeoVerif.Supplement
end ReplayedModule78

-- CGFollowupRobustLemma41Reduction
section ReplayedModule79
open MeasureTheory DoubleCorrRME Finset
open scoped ENNReal BigOperators
namespace CondGeoVerif.Supplement

/-- Exact registered premise, with no assumed proof. -/
def cgRobustPooledStableStatement : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∃ Cα : ℝ, 0 < Cα ∧ ∃ CΔ : ℝ, 0 < CΔ ∧
      ∀ (m d : ℕ), 1 ≤ m → ∀ (P : Measure (Vec d)) [IsProbabilityMeasure P], IsBoundedCovLaw P →
        ∀ q η : ℝ, 0 < q → q < 1 → 0 < η → η < c →
          let α' : ℝ := Cα * (η + Real.log (1 / q) / m)
          let Δ : ℝ := CΔ * (Real.sqrt ((∫ x, ‖x - popMean P‖ ^ 2 ∂P) / m) + Real.sqrt α' +
            Real.sqrt (Real.log (1 / q) / m))
          α' ≤ c →
          ∃ S : Set (Fin m → Vec d), MeasurableSet S ∧
            ENNReal.ofReal (1 - q) ≤ (Measure.pi fun _ : Fin m => P) S ∧
            ∀ Z ∈ S, ∃ I : Finset (Fin m), (1 - α') * (m : ℝ) ≤ I.card ∧
              IsStable Z I α' Δ (popMean P) 1

set_option maxHeartbeats 1500000 in
/-- The registered two-reference theorem follows from the separately
registered pooled-sample stability theorem. -/
theorem cg_robust_lemma_41_of_43 (h43 : cgRobustPooledStableStatement) :
    ∃ c : ℝ, 0 < c ∧ ∃ Cref : ℝ, 0 < Cref ∧ ∃ CΔ : ℝ, 0 < CΔ ∧ ∃ Cρ : ℝ, 0 < Cρ ∧
      ∃ CS : ℝ, 0 < CS ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → 1 ≤ d → ∀ ε α δ : ℝ,
        0 < ε → ε < c → 0 ≤ α → 0 < δ → δ < 1 / 10 →
        let α' := alphaP Cref N n d α δ
        let Δ := deltaP CΔ α'
        let ρ := rhoP Cρ (kappaP α' Δ) N n d δ
        α' ≤ c →
        ∀ (P : Measure (Vec d)) [IsProbabilityMeasure P], IsBoundedCovLaw P →
          ∃ S : Set (Fin N → Fin n → Vec d), MeasurableSet S ∧
            ENNReal.ofReal (1 - δ) ≤ cleanLaw N n P S ∧
            ∀ z ∈ S, ∃ I : Finset (Fin N × Fin n),
              (1 - α') * ((N : ℝ) * n) ≤ I.card ∧
              IsStable (fun k : Fin N × Fin n => z k.1 k.2) I α' Δ (popMean P) 1 ∧
              ∃ J : Finset (Fin N), (1 - ε / 4) * (N : ℝ) ≤ J.card ∧
                IsStable (ztrBatch z I (popMean P)) J (ε / 4) (CS * ρ)
                  (ztrMean z I (popMean P)) (lambdaP ρ ε • 1) := by
  obtain ⟨c₀,c₀p,Cref,Crefp,Cbase,Cbasep,H⟩ := h43
  obtain ⟨Cρ,Cρp,CS,CSp,R⟩ := cg_robust_two_references_of_pooled
  let c := min (1/2:ℝ) (min c₀ (Cref*c₀/2))
  have ch : 0 < c := by dsimp [c]; positivity
  have c1 : c ≤ 1/2 := min_le_left _ _
  have cs : c ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have cq : c ≤ Cref*c₀/2 := (min_le_right _ _).trans (min_le_right _ _)
  let CΔ := Cbase * (1 + 2/Real.sqrt Cref)
  refine ⟨c,ch,Cref,Crefp,CΔ,by positivity,Cρ,Cρp,CS,CSp,?_⟩
  intro N n d Np np dp ε α δ εp εs α0 δp δs
  dsimp only
  intro eh P hp law
  let m := N*n
  have Mnat : 0 < m := by dsimp [m]; positivity
  have M : 0 < (m:ℝ) := by exact_mod_cast Mnat
  have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let q := δ/2
  have qp : 0 < q := by dsimp [q]; positivity
  have q1 : q < 1 := by dsimp [q]; linarith
  have Qp : 0 < 1/q := by positivity
  have L0 : 0 ≤ Lδ δ := by
    apply Real.log_nonneg
    apply (le_div_iff₀ δp).mpr
    linarith
  have logQ : Real.log (1/q) = Lδ δ := by
    unfold Lδ
    congr 1
    dsimp [q]
    field_simp
  let e := alphaP Cref N n d α δ
  let eta := α+(d:ℝ)/m
  have etap : 0 < eta := add_pos_of_nonneg_of_pos α0 (div_pos d0 M)
  have Ee : e = Cref*(eta+Real.log (1/q)/m) := by
    rw [logQ]
    dsimp [e,eta,alphaP,m]
    push_cast
    rw [add_div]
    ring
  have e0 : 0 ≤ e := by rw [Ee,logQ]; positivity
  have eta_le : eta ≤ e / Cref := by
    apply (le_div_iff₀ Crefp).mpr
    rw [Ee,logQ]
    have X : 0 ≤ Lδ δ/(m:ℝ) := by positivity
    nlinarith [mul_nonneg Crefp.le X]
  have small : eta < c₀ := by
    have B : e/Cref ≤ c₀/2 := by
      apply (div_le_iff₀ Crefp).mpr
      exact eh.trans (cq.trans_eq (by ring))
    linarith [eta_le.trans B]
  have ed : e ≤ c₀ := eh.trans cs
  have S := H m d (show 1 ≤ m by omega) P law q eta qp q1 etap small
  simp only [← Ee] at S
  obtain ⟨A,Am,Av,Aok⟩ := S ed
  have size_cast : (m:ℝ) = (N:ℝ)*n := by dsimp [m]; push_cast; rfl
  have trace := cg_robust_cov_trace_le P law
  have d_bound : (∫ x, ‖x - popMean P‖^2 ∂P) / (m:ℝ) ≤ e/Cref := by
    apply (div_le_div_of_nonneg_right trace M.le).trans
    exact (le_add_of_nonneg_left α0 : (d:ℝ)/m ≤ eta).trans eta_le
  have log_bound : Real.log (1/q)/(m:ℝ) ≤ e/Cref := by
    rw [Ee, mul_div_cancel_left₀ _ Crefp.ne']
    linarith
  have Δold :
      Cbase*(Real.sqrt ((∫ x, ‖x - popMean P‖^2 ∂P)/m) + Real.sqrt e +
        Real.sqrt (Real.log (1/q)/m)) ≤ deltaP CΔ e := by
    have D := Real.sqrt_le_sqrt d_bound
    have L := Real.sqrt_le_sqrt log_bound
    rw [Real.sqrt_div e0] at D L
    unfold deltaP CΔ
    apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add D (le_refl _)) L) Cbasep.le).trans_eq
    ring
  have Δold0 : 0 ≤ Cbase*(Real.sqrt ((∫ x, ‖x - popMean P‖^2 ∂P)/m) + Real.sqrt e +
        Real.sqrt (Real.log (1/q)/m)) := by positivity
  have ref := R N n d Np np e (deltaP CΔ e) ε δ e0 (by linarith [c1,eh])
    εp (by linarith [c1,εs]) δp δs P (popMean P) A Am Av
  apply ref
  intro y hy
  obtain ⟨I,hI,Hs⟩ := Aok y hy
  refine ⟨I,?_ ,?_⟩
  · simpa only [size_cast] using hI
  · intro J hJI Jp Jsz
    obtain ⟨u,v⟩ := Hs J hJI Jp Jsz
    exact ⟨u.trans Δold, v.trans (div_le_div_of_nonneg_right (by gcongr) e0)⟩

end CondGeoVerif.Supplement
end ReplayedModule79

open DoubleCorrRME MeasureTheory Set
open scoped ENNReal

open Classical in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ Cref : ℝ, 0 < Cref ∧ ∃ CΔ : ℝ, 0 < CΔ ∧ ∃ Cρ : ℝ, 0 < Cρ ∧
      ∃ CS : ℝ, 0 < CS ∧
      ∀ (N n d : ℕ), 1 ≤ N → 1 ≤ n → 1 ≤ d → ∀ ε α δ : ℝ,
        0 < ε → ε < c → 0 ≤ α → 0 < δ → δ < 1 / 10 →
        let α' := alphaP Cref N n d α δ
        let Δ := deltaP CΔ α'
        let ρ := rhoP Cρ (kappaP α' Δ) N n d δ
        α' ≤ c →
        ∀ (P : Measure (Vec d)) [IsProbabilityMeasure P], IsBoundedCovLaw P →
          ∃ S : Set (Fin N → Fin n → Vec d), MeasurableSet S ∧
            ENNReal.ofReal (1 - δ) ≤ cleanLaw N n P S ∧
            ∀ z ∈ S, ∃ I : Finset (Fin N × Fin n),
              (1 - α') * ((N : ℝ) * n) ≤ I.card ∧
              IsStable (fun k : Fin N × Fin n => z k.1 k.2) I α' Δ (popMean P) 1 ∧
              ∃ J : Finset (Fin N), (1 - ε / 4) * (N : ℝ) ≤ J.card ∧
                IsStable (ztrBatch z I (popMean P)) J (ε / 4) (CS * ρ)
                  (ztrMean z I (popMean P)) (lambdaP ρ ε • 1) := by
  exact CondGeoVerif.Supplement.cg_robust_lemma_41_of_43 CondGeoVerif.Supplement.cg_robust_pooled_optimal

#print axioms solution
