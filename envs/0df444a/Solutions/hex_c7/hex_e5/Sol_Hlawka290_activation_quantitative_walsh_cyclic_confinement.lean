-- Prove2me | solution 1 for Hlawka290.activation_quantitative_walsh_cyclic_confinement
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T20:27:40.542361+00:00
-- url     : https://prove2.me/submissions/b3d9b2ce-f748-4e04-9283-6c3990a8783d

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.MiddlePrimal
open scoped BigOperators

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction
theorem ordinaryAnchor27095_lt_activation : (5419/2000:ℝ) < Real.log 3 / Real.log (3/2) := by
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
  have integers : (3:ℕ)^3419 < 2^5419 := by decide +kernel
  have powers : (3:ℝ)^3419 < 2^5419 := by exact_mod_cast integers
  have bound : (3/2:ℝ)^5419 < (3:ℝ)^2000 := by
    rw [div_pow, div_lt_iff₀ (by positivity), show (5419:ℕ)=3419+2000 by decide, pow_add]
    simpa only [mul_comm ((3:ℝ)^2000)] using mul_lt_mul_of_pos_right powers (by positivity : 0<(3:ℝ)^2000)
  have h := Real.log_lt_log (show 0<(3/2:ℝ)^5419 by positivity) bound
  rw [Real.log_pow, Real.log_pow] at h
  linarith only [h]

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal
private theorem square_rpow_half (p t : ℝ) : (t^2)^(p/2)=|t|^p := by
  rw [← sq_abs,← Real.rpow_natCast _ 2,← Real.rpow_mul (abs_nonneg t)]
  congr 1
  push_cast
  ring

private theorem walsh_power_average_ge {p : ℝ} (hp : 2≤p) (a b c : ℝ) :
    (a^2+b^2+c^2)^(p/2)≤(1/4)*∑ i : Fin 4, |signCenters a b c i|^p := by
  let w (_ : Fin 4) := (1/4:ℝ)
  let X (i : Fin 4) := (signCenters a b c i)^2
  have mass : (∑ i,w i)=1 := by norm_num [w,Fin.sum_univ_four]
  have moment : (∑ i,w i*X i)=a^2+b^2+c^2 := by
    rw [Fin.sum_univ_four]
    change (1/4)*(a+b+c)^2+(1/4)*(a-b-c)^2+
      (1/4)*(-a+b-c)^2+(1/4)*(-a-b+c)^2=a^2+b^2+c^2
    ring
  have H := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w X
    (fun i _ => by dsimp [w]; norm_num) mass (fun i _ => sq_nonneg (signCenters a b c i))
    (show 1≤p/2 by linarith only [hp])
  rw [moment] at H
  simpa only [X,w,square_rpow_half,Finset.mul_sum] using H

theorem walsh_pair_power_le {p : ℝ} (hp : 2≤p) (a b c : ℝ) :
    |a|^p+|b|^p+|c|^p≤(1/4)*∑ i : Fin 4, |signCenters a b c i|^p := by
  have exponent : 1≤p/2 := by linarith only [hp]
  have ab := Real.add_rpow_le_rpow_add (sq_nonneg a) (sq_nonneg b) exponent
  have abc := Real.add_rpow_le_rpow_add (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg c) exponent
  simp only [square_rpow_half] at ab abc
  exact (add_le_add ab le_rfl).trans (abc.trans (walsh_power_average_ge hp _ _ _))

private theorem critical_power_activation : (3/2:ℝ)^criticalP=3 := by
  have log_ne := (Real.log_pos (by norm_num : (1:ℝ)<3/2)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/2),criticalP,
    show Real.log (3/2)*(Real.log 3/Real.log (3/2))=Real.log 3 by field_simp [log_ne],
    Real.exp_log (by norm_num : (0:ℝ)<3)]

noncomputable def endpointFourRows (P : PairSignMatrix) : Fin 4→Fin 3→ℝ :=
  ![-pairOrbitTotal P,pairOrbitRow P 0,pairOrbitRow P 1,pairOrbitRow P 2]

noncomputable def endpointFourMass (p : ℝ) (P : PairSignMatrix) : ℝ :=
  ∑ i, lpNorm p (endpointFourRows P i)

noncomputable def endpointWeightDeviation (p : ℝ) (P : PairSignMatrix) : ℝ :=
  ∑ i, (lpNorm p (endpointFourRows P i)/endpointFourMass p P-1/4)^2

end HlawkaSchatten.MiddlePrimal

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem two_power_sub_two_lower {p : ℝ} (hp : (27/10:ℝ) ≤ p) :
    (8/5:ℝ) ≤ (2:ℝ) ^ (p-2) := by
  have anchor : (8/5:ℝ) ≤ (2:ℝ) ^ (7/10:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : 0≤(8/5:ℝ))
      (Real.rpow_nonneg (by norm_num) _) (by norm_num : 0<(10:ℝ))).1
    rw [←Real.rpow_mul (by norm_num : 0≤(2:ℝ)), show (7/10:ℝ)*10=(7:ℝ) by norm_num]
    norm_num [Real.rpow_natCast]
  exact anchor.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp]))

private theorem walsh_normalized_pair_quadratic {p x : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (hx : 0≤x) (hxU : x≤1) :
    1+(9/5:ℝ)*x^2≤((1+x)^p+(1-x)^p)/2 := by
  let F (t : ℝ) := ((1+t)^p+(1-t)^p)/2-(9/5:ℝ)*t^2
  let G (t : ℝ) := p/2*((1+t)^(p-1)-(1-t)^(p-1))-(18/5:ℝ)*t
  let H (t : ℝ) := p*(p-1)/2*((1+t)^(p-2)+(1-t)^(p-2))-18/5
  have plus (t : ℝ) : HasDerivAt (fun y : ℝ => 1+y) 1 t := by
    exact (hasDerivAt_id t).const_add 1
  have minus (t : ℝ) : HasDerivAt (fun y : ℝ => 1-y) (-1) t := by
    exact HasDerivAt.const_sub 1 (hasDerivAt_id t)
  have first (t : ℝ) : HasDerivAt F (G t) t := by
    have da := (plus t).rpow_const (p:=p) (Or.inr (by linarith only [hp]))
    have db := (minus t).rpow_const (p:=p) (Or.inr (by linarith only [hp]))
    have dc := ((hasDerivAt_id t).pow 2).const_mul (9/5:ℝ)
    convert ((da.add db).div_const 2).sub dc using 1 <;> try rfl
    norm_num [G] <;> ring
  have second (t : ℝ) : HasDerivAt G (H t) t := by
    have da := (plus t).rpow_const (p:=p-1) (Or.inr (by linarith only [hp]))
    have db := (minus t).rpow_const (p:=p-1) (Or.inr (by linarith only [hp]))
    have dc := (hasDerivAt_id t).const_mul (18/5:ℝ)
    convert ((da.sub db).const_mul (p/2)).sub dc using 1 <;> try rfl
    simp only [H,show p-1-1=p-2 by ring]
    ring
  have curvature (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : 0≤H t := by
    have bound := Real.rpow_add_le_add_rpow (by linarith only [ht.1] : 0≤1+t)
      (sub_nonneg.mpr ht.2.le) (show 0≤p-2 by linarith only [hp])
      (show p-2≤1 by linarith only [hpU])
    rw [show 1+t+(1-t)=(2:ℝ) by ring] at bound
    have hpProd : (459/100:ℝ)≤p*(p-1) := by
      calc
        _ = (27/10:ℝ)*(17/10) := by norm_num
        _ ≤ _ := mul_le_mul hp (by linarith only [hp]) (by norm_num) (by linarith only [hp])
    unfold H
    apply sub_nonneg.mpr
    calc
      _ ≤ ((459/100:ℝ)/2)*(8/5) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith only [hpProd]) ((two_power_sub_two_lower hp).trans bound)
        (by norm_num) (by linarith only [hpProd])
  have convex : ConvexOn ℝ (Icc (0:ℝ) 1) F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f':=G) (f'':=H) (convex_Icc _ _)
      (fun t _ => (first t).continuousAt.continuousWithinAt)
      (fun t _ => (first t).hasDerivWithinAt) (fun t _ => (second t).hasDerivWithinAt) ?_
    simpa only [interior_Icc] using curvature
  rcases hx.eq_or_lt with rfl | xpos
  · norm_num
  have at_zero : HasDerivAt F 0 0 := by simpa [G] using first 0
  have secant := convex.le_slope_of_hasDerivAt (by norm_num : (0:ℝ)∈Icc 0 1) ⟨hx,hxU⟩ xpos at_zero
  rw [slope_def_field] at secant
  have difference := (le_div_iff₀ (sub_pos.mpr xpos)).mp secant
  have fzero : F 0=1 := by norm_num [F]
  rw [fzero] at difference
  dsimp only [F] at difference
  linarith only [difference]

/-- A quantitative two-point form of the scalar Clarkson estimate in the activation band. -/
theorem walsh_pair_mean_quadratic {p m t : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (hm : 0<m) (ht : |t|≤m) :
    m^p+(9/5:ℝ)*m^(p-2)*t^2≤(|m+t|^p+|m-t|^p)/2 := by
  have positive := le_of_lt hm
  have bounded : 0≤|t|/m := div_nonneg (abs_nonneg _) positive
  have normalized := walsh_normalized_pair_quadratic hp hpU bounded ((div_le_one hm).mpr ht)
  have powPositive := Real.rpow_nonneg positive p
  have scaled := mul_le_mul_of_nonneg_left normalized powPositive
  have up : m*(1+|t|/m)=m+|t| := by field_simp
  have down : m*(1-|t|/m)=m-|t| := by field_simp
  have plus : m^p*(1+|t|/m)^p=(m+|t|)^p := by
    rw [←Real.mul_rpow positive (by linarith only [bounded]),up]
  have minus : m^p*(1-|t|/m)^p=(m-|t|)^p := by
    rw [←Real.mul_rpow positive (sub_nonneg.mpr ((div_le_one hm).mpr ht)),down]
  have power : m^p=m^(p-2)*m^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_add hm]
    congr 1
    push_cast
    ring
  have scaledTail : m^p*((9/5:ℝ)*(|t|/m)^2)=(9/5:ℝ)*m^(p-2)*t^2 := by
    rw [power,div_pow,sq_abs]
    field_simp
  have unabs : m^p+(9/5:ℝ)*m^(p-2)*t^2≤((m+|t|)^p+(m-|t|)^p)/2 := by
    calc
      _ = m^p*(1+(9/5:ℝ)*(|t|/m)^2) := by rw [mul_add,mul_one,scaledTail]
      _ ≤ _ := scaled
      _ = _ := by rw [←mul_div_assoc,mul_add,plus,minus]
  rcases le_or_gt 0 t with tpos | tneg
  · simpa [abs_of_nonneg tpos,abs_of_nonneg (by linarith only [hm,tpos] : 0≤m+t),
      abs_of_nonneg (sub_nonneg.mpr ((abs_le.mp ht).2))] using unabs
  · rw [abs_of_nonpos tneg.le,show m+ -t=m-t by ring,show m- -t=m+t by ring] at unabs
    rw [abs_of_nonneg (by linarith only [hm,tneg] : 0≤m-t),
      abs_of_nonneg (by linarith only [(abs_le.mp ht).1] : 0≤m+t),add_comm ((m+t)^p)]
    exact unabs


noncomputable def endpointWalshPowerMean (p a b c : ℝ) : ℝ :=
  (1/4)*∑ j : Fin 4, |signCenters a b c j|^p

private noncomputable def pairPowerMean (p a b : ℝ) : ℝ := (|a+b|^p+|a-b|^p)/2

private theorem walsh_split_last (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = (pairPowerMean p (a+b) c+pairPowerMean p (a-b) c)/2 := by
  unfold endpointWalshPowerMean pairPowerMean
  rw [Fin.sum_univ_four]
  change (1/4:ℝ)*(|a+b+c|^p+|a-b-c|^p+|-a+b-c|^p+|-a-b+c|^p)=_
  rw [show -a+b-c=-(a-b+c) by ring,show -a-b+c=-(a+b-c) by ring,abs_neg,abs_neg]
  ring

private theorem walsh_split_tails (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = (pairPowerMean p a (b+c)+pairPowerMean p a (b-c))/2 := by
  rw [walsh_split_last]
  unfold pairPowerMean
  rw [show a+b+c=a+(b+c) by ring,show a+b-c=a+(b-c) by ring,
    show a-b+c=a-(b-c) by ring,show a-b-c=a-(b+c) by ring]
  ring

private theorem pairPowerMean_ge {p : ℝ} (hp : 2≤p) (a b : ℝ) :
    |a|^p+|b|^p≤pairPowerMean p a b := by
  have h := walsh_pair_power_le hp a b 0
  change |a|^p+|b|^p+|(0:ℝ)|^p≤endpointWalshPowerMean p a b 0 at h
  rw [walsh_split_last] at h
  unfold pairPowerMean at h ⊢
  simp only [abs_zero,Real.zero_rpow (by linarith only [hp] : p≠0),add_zero,sub_zero] at h
  linarith only [h]

private theorem abs_rpow_split {p : ℝ} (hp : 0<p) (x : ℝ) :
    |x|^p=|x|^(p-2)*x^2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hp.ne']
  rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_add (abs_pos.mpr hx)]
  congr 1
  push_cast
  ring

/-- The excess Walsh moment controls the smaller of any two pair entries. -/
theorem walsh_power_overlap_lower {p m t s : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (hm : 0<m) (ht : |t|≤m) :
    (4/5:ℝ)*m^(p-2)*t^2≤endpointWalshPowerMean p m t s-(m^p+|t|^p+|s|^p) := by
  have split := walsh_split_last p m t s
  have spec : 2≤p := by linarith only [hp]
  have plus := pairPowerMean_ge spec (m+t) s
  have minus := pairPowerMean_ge spec (m-t) s
  have wt := walsh_pair_mean_quadratic hp hpU hm ht
  change m^p+(9/5:ℝ)*m^(p-2)*t^2≤pairPowerMean p m t at wt
  have pow := Real.rpow_le_rpow (abs_nonneg t) ht (show 0≤p-2 by linarith only [hp])
  have tail : |t|^p≤m^(p-2)*t^2 := by
    rw [abs_rpow_split (by linarith only [hp])]
    exact mul_le_mul_of_nonneg_right pow (sq_nonneg _)
  unfold pairPowerMean at plus minus wt split
  nlinarith only [plus,minus,wt,split,tail]

private theorem eighth_power_le_quarter {p : ℝ} (hp : (27/10:ℝ)≤p) :
    (1/8:ℝ)^(p-2)≤1/4 := by
  have anchor : (1/8:ℝ)^(7/10:ℝ)≤1/4 := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : 0≤(1/4:ℝ)) (by norm_num : 0<(10:ℝ))).1
    rw [←Real.rpow_mul (by norm_num : 0≤(1/8:ℝ)),show (7/10:ℝ)*10=(7:ℝ) by norm_num]
    norm_num [Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (by linarith only [hp])).trans anchor

private theorem small_tail_power_le {p m b : ℝ} (hp : (27/10:ℝ)≤p) (hm : 0<m) (hb : |b|≤m/8) :
    |b|^p≤m^(p-2)*b^2/4 := by
  have power := Real.rpow_le_rpow (abs_nonneg b) hb (show 0≤p-2 by linarith only [hp])
  rw [show m/8=m*(1/8) by ring,Real.mul_rpow hm.le (by norm_num : 0≤(1/8:ℝ))] at power
  have cap := power.trans (mul_le_mul_of_nonneg_left (eighth_power_le_quarter hp) (Real.rpow_nonneg hm.le _))
  rw [abs_rpow_split (by linarith only [hp])]
  calc
    _ ≤ (m^(p-2)*(1/4))*b^2 := mul_le_mul_of_nonneg_right cap (sq_nonneg _)
    _ = _ := by ring

/-- Once both tails are small, their squared masses are controlled jointly. -/
theorem walsh_power_two_small_tails_lower {p m b c : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (hm : 0<m) (hb : |b|≤m/8) (hc : |c|≤m/8) :
    (3/2:ℝ)*m^(p-2)*(b^2+c^2)≤endpointWalshPowerMean p m b c-(m^p+|b|^p+|c|^p) := by
  have hsum : |b|+|c|≤m := by linarith only [hm,hb,hc]
  have difference : |b-c|≤m := by
    have bound := abs_add_le b (-c)
    rw [abs_neg,←sub_eq_add_neg] at bound
    exact bound.trans hsum
  have plus := walsh_pair_mean_quadratic hp hpU hm ((abs_add_le b c).trans hsum)
  have minus := walsh_pair_mean_quadratic hp hpU hm difference
  have split := walsh_split_tails p m b c
  have tb := small_tail_power_le hp hm hb
  have tc := small_tail_power_le hp hm hc
  have nonneg : 0≤m^(p-2)*(b^2+c^2) := by positivity
  unfold pairPowerMean at split
  nlinarith only [plus,minus,split,tb,tc,nonneg]


end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
open scoped BigOperators


namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem activation_half_power_surplus {p : ℝ} (band : p∈Icc criticalP (271/100)) :
    (1/2:ℝ)^p-3*(1/3:ℝ)^p≤1/24000 := by
  have hp : (27/10:ℝ)≤p := (by
    have anchor : (5419/2000:ℝ)<criticalP := ordinaryAnchor27095_lt_activation
    linarith only [anchor] : (27/10:ℝ)≤criticalP).trans band.1
  have halfAnchor : (1/2:ℝ)^(27/10:ℝ)≤1/6 := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (0:ℝ)≤1/6) (by norm_num : (0:ℝ)<10)).1
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),show (27/10:ℝ)*10=(27:ℝ) by norm_num]
    norm_num [Real.rpow_natCast]
  have half : (1/2:ℝ)^p≤1/6 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp).trans halfAnchor
  have ratio : 3*(1/3:ℝ)^p=(1/2:ℝ)^p*(3/2:ℝ)^(criticalP-p) := by
    calc
      _ = (3/2:ℝ)^criticalP*(1/3:ℝ)^p := by rw [critical_power_activation]
      _ = ((3/2:ℝ)^(criticalP-p)*(3/2:ℝ)^p)*(1/3:ℝ)^p := by
        rw [←Real.rpow_add (by norm_num : (0:ℝ)<3/2),sub_add_cancel]
      _ = _ := by
        rw [mul_assoc,←Real.mul_rpow (by norm_num : (0:ℝ)≤3/2)
          (by norm_num : (0:ℝ)≤1/3),show (3/2:ℝ)*(1/3)=1/2 by norm_num,mul_comm]
  have log₀ : 0≤Real.log (3/2) := Real.log_nonneg (by norm_num)
  have log₁ : Real.log (3/2)≤1/2 := by
    have bound := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/2)
    linarith only [bound]
  have d : p-criticalP≤1/2000 := by
    have anchor : (5419/2000:ℝ)<criticalP := ordinaryAnchor27095_lt_activation
    linarith only [band.2,anchor]
  have product : Real.log (3/2)*(p-criticalP)≤(1/2:ℝ)*(1/2000) :=
    mul_le_mul log₁ d (sub_nonneg.mpr band.1) (by norm_num)
  have cap : 1-(3/2:ℝ)^(criticalP-p)≤1/4000 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/2)]
    nlinarith only [product,Real.add_one_le_exp (Real.log (3/2)*(criticalP-p))]
  have nonneg : 0≤1-(3/2:ℝ)^(criticalP-p) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3/2),sub_nonneg,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos log₀ (sub_nonpos.mpr band.1)
  rw [ratio]
  calc
    _ = (1/2:ℝ)^p*(1-(3/2:ℝ)^(criticalP-p)) := by ring
    _ ≤ (1/6:ℝ)*(1/4000) := mul_le_mul half cap nonneg (by norm_num)
    _ = _ := by norm_num

private theorem activation_weight_power_concave {p : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100) :
    ConcaveOn ℝ (Icc (119/250:ℝ) (131/250)) (fun x => x^p-(17/10:ℝ)*x^2) := by
  let F (x : ℝ) := x^p-(17/10:ℝ)*x^2
  let G (x : ℝ) := p*x^(p-1)-(17/5:ℝ)*x
  let H (x : ℝ) := p*(p-1)*x^(p-2)-17/5
  have first (x : ℝ) : HasDerivAt F (G x) x := by
    have pow := Real.hasDerivAt_rpow_const (x:=x) (p:=p) (Or.inr (by linarith only [hp]))
    have quad := ((hasDerivAt_id x).pow 2).const_mul (17/10:ℝ)
    convert pow.sub quad using 1 <;> try rfl
    norm_num [G] <;> ring
  have second (x : ℝ) : HasDerivAt G (H x) x := by
    have pow := (Real.hasDerivAt_rpow_const (x:=x) (p:=p-1) (Or.inr (by linarith only [hp]))).const_mul p
    have linear := (hasDerivAt_id x).const_mul (17/5:ℝ)
    convert pow.sub linear using 1 <;> try rfl
    simp only [H,show p-1-1=p-2 by ring]
    ring
  have anchor : (131/250:ℝ)^(7/10:ℝ)≤7/10 := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (0:ℝ)≤7/10) (by norm_num : (0:ℝ)<10)).1
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤131/250),show (7/10:ℝ)*10=(7:ℝ) by norm_num]
    norm_num [Real.rpow_natCast]
  have curvature (x : ℝ) (hx : x∈Ioo (119/250:ℝ) (131/250)) : H x≤0 := by
    have xpos : 0≤x := (by norm_num : (0:ℝ)≤119/250).trans hx.1.le
    have power : x^(p-2)≤7/10 := by
      refine (Real.rpow_le_rpow xpos hx.2.le (by linarith only [hp])).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith only [hp])).trans anchor
    have product : p*(p-1)≤(271/100:ℝ)*(171/100) :=
      mul_le_mul hpU (by linarith only [hpU]) (by linarith only [hp]) (by norm_num)
    unfold H
    have upper := mul_le_mul product power (Real.rpow_nonneg xpos _) (by norm_num :
      (0:ℝ)≤(271/100)*(171/100))
    nlinarith only [upper]
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f':=G) (f'':=H) (convex_Icc _ _)
    (fun x _ => (first x).continuousAt.continuousWithinAt)
    (fun x _ => (first x).hasDerivWithinAt) (fun x _ => (second x).hasDerivWithinAt) ?_
  simpa only [interior_Icc] using curvature

/-- The most nearly uniform four-row weights leave at most this amount for
both the pair-power mean deficit and coordinate overlap. -/
theorem activation_small_uniform_walsh_surplus {p : ℝ} (band : p∈Icc criticalP (271/100))
    (w : Fin 4→ℝ) (mass : (∑ i,w i)=1)
    (near : (∑ i,(w i-1/4)^2)≤(3/250:ℝ)^2) :
    (1/4:ℝ)*(∑ i,(2*w i)^p)≤3*(1/3:ℝ)^p+3/10000 := by
  have hp : (27/10:ℝ)≤p := (by
    have anchor : (5419/2000:ℝ)<criticalP := ordinaryAnchor27095_lt_activation
    linarith only [anchor] : (27/10:ℝ)≤criticalP).trans band.1
  let u (i : Fin 4) := 2*w i
  let μ (_ : Fin 4) := (1/4:ℝ)
  have bounded (i : Fin 4) : u i∈Icc (119/250:ℝ) (131/250) := by
    have each := (Finset.single_le_sum (fun j (_ : j∈Finset.univ) =>
      sq_nonneg (w j-1/4)) (Finset.mem_univ i)).trans near
    rw [←sq_abs] at each
    have absBound := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤3/250)).mp each
    obtain ⟨lo,hi⟩ := abs_le.mp absBound
    dsimp [u]
    exact ⟨by linarith only [lo],by linarith only [hi]⟩
  have mid : (∑ i,μ i • u i)=(1/2:ℝ) := by
    simp only [μ,u,smul_eq_mul,←mul_assoc,←Finset.mul_sum,mass,mul_one]
    norm_num
  have one : (∑ i,μ i)=1 := by norm_num [μ,Fin.sum_univ_four]
  have jensen := (activation_weight_power_concave hp band.2).le_map_sum
    (t:=Finset.univ) (w:=μ) (p:=u) (fun i _ => by norm_num [μ]) one (fun i _ => bounded i)
  rw [mid] at jensen
  have bound : (1/4:ℝ)*(∑ i,(2*w i)^p)≤(1/2:ℝ)^p+(17/10:ℝ)*(∑ i,(w i-1/4)^2) := by
    simp only [μ,u,smul_eq_mul,Fin.sum_univ_four] at jensen mass ⊢
    nlinarith only [jensen,mass]
  have extra := activation_half_power_surplus band
  linarith only [bound,extra,near]


end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem tangent_power_quadratic {p a x : ℝ} (hp : 2≤p) (ha : 0<a) (hx : 0≤x) :
    a^p+p*a^(p-1)*(x-a)+(p-1)*a^(p-2)*(x-a)^2≤x^p := by
  let t := x/a
  have t₀ : 0≤t := div_nonneg hx ha.le
  have identity : a*t=x := by
    unfold t
    field_simp
  have bernoulli : 1+(p-1)*(t-1)≤t^(p-1) := by
    simpa only [show 1+(t-1)=t by ring] using
      (one_add_mul_self_le_rpow_one_add (s:=t-1) (p:=p-1)
        (by linarith only [t₀]) (by linarith only [hp]))
  have power : t*t^(p-1)=t^p := by
    rcases eq_or_lt_of_le t₀ with zero | pos
    · rw [←zero,zero_mul,Real.zero_rpow (by linarith only [hp] : p≠0)]
    calc
      _ = t^(1:ℝ)*t^(p-1) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add pos,show (1:ℝ)+(p-1)=p by ring]
  have poly : 1+p*(t-1)+(p-1)*(t-1)^2≤t^p := by
    calc
      _ = t*(1+(p-1)*(t-1)) := by ring
      _ ≤ t*t^(p-1) := mul_le_mul_of_nonneg_left bernoulli t₀
      _ = _ := power
  have h1 : a^(p-1)*a=a^p := by
    calc
      _ = a^(p-1)*a^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add ha,sub_add_cancel]
  have h2 : a^(p-2)*a^2=a^p := by
    rw [←Real.rpow_natCast,←Real.rpow_add ha]
    congr 1
    push_cast
    ring
  have dx : x-a=a*(t-1) := by rw [mul_sub,mul_one,identity]
  have linear : p*a^(p-1)*(x-a)=a^p*(p*(t-1)) := by
    rw [dx]
    calc
      _ = (a^(p-1)*a)*(p*(t-1)) := by ring
      _ = _ := by rw [h1]
  have quadratic : (p-1)*a^(p-2)*(x-a)^2=a^p*((p-1)*(t-1)^2) := by
    rw [dx,mul_pow]
    calc
      _ = (a^(p-2)*a^2)*((p-1)*(t-1)^2) := by ring
      _ = _ := by rw [h2]
  rw [linear,quadratic]
  calc
    _ = a^p*(1+p*(t-1)+(p-1)*(t-1)^2) := by ring
    _ ≤ a^p*t^p := mul_le_mul_of_nonneg_left poly (Real.rpow_nonneg ha.le _)
    _ = _ := by rw [←Real.mul_rpow ha.le t₀,identity]

theorem activation_pair_power_mean_stability {p M : ℝ} {r : Fin 3→ℝ}
    (hp : (27/10:ℝ)≤p) (hpU : p≤271/100) (hM : 1≤M) (mass : (∑ i,r i)=M)
    (rows : ∀ i,0≤r i) :
    3*(M/3)^p+(2/5:ℝ)*(∑ i,(r i-M/3)^2)≤∑ i,(r i)^p := by
  let a := M/3
  have aLower : (1/3:ℝ)≤a := by dsimp [a]; linarith only [hM]
  have aPos : 0<a := (by norm_num : (0:ℝ)<1/3).trans_le aLower
  have ref : (2/5:ℝ)≤(1/3:ℝ)^(3/4:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ)≤2/5)
      (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)<4)).1
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/3),show (3/4:ℝ)*4=(3:ℝ) by norm_num]
    norm_num [Real.rpow_natCast]
  have power : (2/5:ℝ)≤a^(p-2) :=
    ref.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith only [hpU])).trans
      (Real.rpow_le_rpow (by norm_num) aLower (by linarith only [hp])))
  have coef : (2/5:ℝ)≤(p-1)*a^(p-2) := by
    calc
      _ ≤ _ := power
      _ = 1*a^(p-2) := by rw [one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hp]) (Real.rpow_nonneg aPos.le _)
  have each (i : Fin 3) : a^p+p*a^(p-1)*(r i-a)+(2/5:ℝ)*(r i-a)^2≤(r i)^p := by
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right coef (sq_nonneg (r i-a)))).trans ?_
    exact tangent_power_quadratic (by linarith only [hp]) aPos (rows i)
  have summed := Finset.sum_le_sum (s:=Finset.univ) fun i _ => each i
  rw [Fin.sum_univ_three] at summed mass ⊢
  have cancel : p*a^(p-1)*(r 0-a)+p*a^(p-1)*(r 1-a)+p*a^(p-1)*(r 2-a)=0 := by
    calc
      _ = p*a^(p-1)*(r 0+r 1+r 2-3*a) := by ring
      _ = _ := by rw [mass]; dsimp [a]; ring
  change 3*a^p+(2/5:ℝ)*((r 0-a)^2+(r 1-a)^2+(r 2-a)^2)≤_
  nlinarith only [summed,cancel]

theorem activation_pair_norms_close {p M : ℝ} {r : Fin 3→ℝ}
    (hp : (27/10:ℝ)≤p) (hpU : p≤271/100) (hM : 1≤M) (mass : (∑ i,r i)=M)
    (rows : ∀ i,0≤r i) (bound : (∑ i,(r i)^p)≤3*(1/3:ℝ)^p+3/10000) :
    M≤1001/1000 ∧ ∀ i, |r i-M/3|≤7/250 := by
  have stable := activation_pair_power_mean_stability hp hpU hM mass rows
  have power : (1/3:ℝ)^p≤(M/3)^p :=
    Real.rpow_le_rpow (by norm_num) (by linarith only [hM]) (by linarith only [hp])
  have noNeg : 0≤(2/5:ℝ)*(∑ i,(r i-M/3)^2) := by positivity
  have baseLower : (1/7:ℝ)≤3*(1/3:ℝ)^p := by
    have anchor : (1/7:ℝ)≤(1/3:ℝ)^(7/4:ℝ) := by
      apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ)≤1/7)
        (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)<4)).1
      rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/3),show (7/4:ℝ)*4=(7:ℝ) by norm_num]
      norm_num [Real.rpow_natCast]
    refine anchor.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith only [hpU] : p-1≤7/4)).trans_eq ?_)
    calc
      _ = 3*((1/3:ℝ)^(p-1)*(1/3)^(1:ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_add (by norm_num : (0:ℝ)<1/3),sub_add_cancel]
  have bernoulli : 1+p*(M-1)≤M^p := by
    simpa only [show 1+(M-1)=M by ring] using (one_add_mul_self_le_rpow_one_add
      (s:=M-1) (p:=p) (by linarith only [hM]) (by linarith only [hp]))
  have scaled : 3*(M/3)^p=3*(1/3:ℝ)^p*M^p := by
    rw [show M/3=(1/3:ℝ)*M by ring,Real.mul_rpow (by norm_num) (by linarith only [hM])]
    ring
  have gap : 3*(1/3:ℝ)^p*(p*(M-1))≤3/10000 := by
    have b := mul_le_mul_of_nonneg_left bernoulli (show 0≤3*(1/3:ℝ)^p by positivity)
    nlinarith only [stable,bound,noNeg,scaled,b]
  have lower : (1/7:ℝ)*(27/10)*(M-1)≤3*(1/3:ℝ)^p*(p*(M-1)) := by
    have d := sub_nonneg.mpr hM
    have h := mul_le_mul baseLower hp (by norm_num : (0:ℝ)≤27/10) (show 0≤3*(1/3:ℝ)^p by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h d
  refine ⟨by linarith only [lower.trans gap],?_⟩
  intro i
  have one := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => sq_nonneg (r j-M/3)) (Finset.mem_univ i)
  have squared : (r i-M/3)^2≤(7/250:ℝ)^2 := by nlinarith only [stable,bound,power,one]
  rw [←sq_abs] at squared
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp squared


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable def activationWalshColumnGap (p : ℝ) (a : Fin 3 → ℝ) : ℝ :=
  endpointWalshPowerMean p (a 0) (a 1) (a 2) - ∑ i, |a i|^p

theorem activationWalshColumnGap_nonneg {p : ℝ} (hp : 2 ≤ p) (a : Fin 3 → ℝ) :
    0 ≤ activationWalshColumnGap p a := by
  apply sub_nonneg.mpr
  rw [Fin.sum_univ_three]
  exact walsh_pair_power_le hp (a 0) (a 1) (a 2)

private theorem walshPowerMean_expanded (p a b c : ℝ) :
    endpointWalshPowerMean p a b c =
      (1/4)*(|a+b+c|^p+|a-b-c|^p+|-a+b-c|^p+|-a-b+c|^p) := by
  rw [endpointWalshPowerMean,Fin.sum_univ_four]
  rfl

private theorem walshPowerMean_swap01 (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = endpointWalshPowerMean p b a c := by
  rw [walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show b+a+c=a+b+c by ring,show b-a-c= -a+b-c by ring,
    show -b+a-c=a-b-c by ring,show -b-a+c= -a-b+c by ring]
  ring

private theorem walshPowerMean_swap02 (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = endpointWalshPowerMean p c b a := by
  rw [walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show c+b+a=a+b+c by ring,show c-b-a= -a-b+c by ring,
    show -c+b-a= -a+b-c by ring,show -c-b+a=a-b-c by ring]
  ring

private theorem walshPowerMean_swap12 (p a b c : ℝ) :
    endpointWalshPowerMean p a b c = endpointWalshPowerMean p a c b := by
  rw [walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show a+c+b=a+b+c by ring,show a-c-b=a-b-c by ring,
    show -a+c-b= -a-b+c by ring,show -a-c+b= -a+b-c by ring]
  ring

private theorem walshPowerMean_abs (p a b c : ℝ) :
    endpointWalshPowerMean p |a| b c = endpointWalshPowerMean p a b c := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  rw [abs_of_nonpos ha,walshPowerMean_expanded,walshPowerMean_expanded]
  rw [show -a+b+c= -(a-b-c) by ring,show -a-b-c= -(a+b+c) by ring,
    show -(-a)+b-c= -(-a-b+c) by ring,show -(-a)-b+c= -(-a+b-c) by ring]
  rw [abs_neg,abs_neg,abs_neg,abs_neg]
  ring

theorem activationWalshColumnGap_order (p : ℝ) (a : Fin 3 → ℝ) (i k l : Fin 3)
    (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l) :
    activationWalshColumnGap p a =
      endpointWalshPowerMean p |a i| (a k) (a l) - (|a i|^p+|a k|^p+|a l|^p) := by
  rw [activationWalshColumnGap,Fin.sum_univ_three,walshPowerMean_abs]
  fin_cases i <;> fin_cases k <;> fin_cases l <;> try simp_all
  · rw [walshPowerMean_swap12 p (a 0) (a 1) (a 2)]
    ring
  · rw [walshPowerMean_swap01 p (a 0) (a 1) (a 2)]
    ring
  · rw [walshPowerMean_swap01 p (a 0) (a 1) (a 2),walshPowerMean_swap12 p (a 1) (a 0) (a 2)]
    ring
  · rw [walshPowerMean_swap02 p (a 0) (a 1) (a 2),walshPowerMean_swap12 p (a 2) (a 1) (a 0)]
    ring
  · rw [walshPowerMean_swap02 p (a 0) (a 1) (a 2)]
    ring

theorem activation_walsh_moment_identity {p : ℝ} (hp : 0 < p) (P : PairSignMatrix) :
    (∑ j, activationWalshColumnGap p (fun i => P i j)) + (∑ i, lpNorm p (P i)^p) =
      (1/4)*∑ i, (2*lpNorm p (endpointFourRows P i))^p := by
  let W := signCenters (P 0) (P 1) (P 2)
  have row (i : Fin 4) : W i = (-2:ℝ) • endpointFourRows P i := by
    ext j
    fin_cases i
    · change P 0 j+P 1 j+P 2 j=(-2)*(-(1/2*(P 0 j+P 1 j+P 2 j)))
      ring
    · change P 0 j-P 1 j-P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 0 j)
      ring
    · change -P 0 j+P 1 j-P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 1 j)
      ring
    · change -P 0 j-P 1 j+P 2 j=(-2)*((1/2)*(P 0 j+P 1 j+P 2 j)-P 2 j)
      ring
  have power_row (i : Fin 4) : (∑ j, |W i j|^p)=(2*lpNorm p (endpointFourRows P i))^p := by
    rw [show (∑ j, |W i j|^p)=powerSum p (W i) from rfl,powerSum_eq_lpNorm_rpow hp,row,lpNorm_smul hp]
    norm_num
  have basis (i : Fin 4) (j : Fin 3) : signCenters (P 0 j) (P 1 j) (P 2 j) i=W i j := by
    fin_cases i <;> rfl
  have source : (∑ j : Fin 3, ∑ i : Fin 3, |P i j|^p)=∑ i, lpNorm p (P i)^p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => powerSum_eq_lpNorm_rpow hp (P i)
  simp only [activationWalshColumnGap,endpointWalshPowerMean,basis,Finset.sum_sub_distrib]
  rw [source,sub_add_cancel,←Finset.mul_sum,Finset.sum_comm]
  simp only [power_row]

theorem activation_walsh_small_gap {p : ℝ} (hp : criticalP≤p) (hpU : p≤271/100)
    (P : PairSignMatrix) (mass : endpointFourMass p P=1) (adverse : 1≤pairOrbitMass p P)
    (near : endpointWeightDeviation p P≤(3/250:ℝ)^2) :
    (∑ j, activationWalshColumnGap p (fun i => P i j)) ≤ 3/10000 ∧
      pairOrbitMass p P ≤ 1001/1000 ∧
      ∀ i, |lpNorm p (P i)-pairOrbitMass p P/3|≤7/250 := by
  have lo : (27/10:ℝ)≤p := by
    have anchor := ordinaryAnchor27095_lt_activation
    unfold criticalP at hp
    linarith only [hp,anchor]
  have sign : 0<p := by linarith only [lo]
  have p2 : 2≤p := by linarith only [lo]
  have near' : (∑ i, (lpNorm p (endpointFourRows P i)-1/4)^2)≤(3/250:ℝ)^2 := by
    simpa only [endpointWeightDeviation,mass,div_one] using near
  have target := activation_small_uniform_walsh_surplus ⟨hp,hpU⟩
    (fun i => lpNorm p (endpointFourRows P i)) mass near'
  have equation := activation_walsh_moment_identity sign P
  have gap_nonneg : 0≤∑ j,activationWalshColumnGap p (fun i => P i j) :=
    Finset.sum_nonneg fun j _ => activationWalshColumnGap_nonneg p2 _
  have stable := activation_pair_power_mean_stability lo hpU adverse rfl (fun i => lpNorm_nonneg p (P i))
  have min_power : (1/3:ℝ)^p≤(pairOrbitMass p P/3)^p :=
    Real.rpow_le_rpow (by norm_num) (by linarith only [adverse]) sign.le
  have square : 0≤(2/5:ℝ)*(∑ i,(lpNorm p (P i)-pairOrbitMass p P/3)^2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have upper : (∑ i, lpNorm p (P i)^p)≤3*(1/3:ℝ)^p+3/10000 := by
    linarith only [equation,target,gap_nonneg]
  exact ⟨by linarith only [equation,target,stable,square,min_power],
    activation_pair_norms_close lo hpU adverse rfl (fun i => lpNorm_nonneg p (P i)) upper⟩


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem activation_power_tangent {p m x : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (hm : (3/10:ℝ)≤m) (hx : m≤x) : (3/10:ℝ)*(x-m)≤x^p-m^p := by
  have mPos : 0<m := by linarith only [hm]
  have p2 : 2≤p := by linarith only [hp]
  have raw := tangent_power_quadratic p2 mPos (mPos.le.trans hx)
  have ref : (3/25:ℝ)≤(3/10:ℝ)^(7/4:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ)≤3/25)
      (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)<4)).1
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤3/10),show (7/4:ℝ)*4=(7:ℝ) by norm_num]
    norm_num [Real.rpow_natCast]
  have pow : (3/25:ℝ)≤m^(p-1) := ref.trans <|
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith only [hpU] : p-1≤7/4)).trans <|
    Real.rpow_le_rpow (by norm_num) hm (by linarith only [hp])
  have coef : (3/10:ℝ)≤p*m^(p-1) := by
    have prod := mul_le_mul hp pow (by norm_num : (0:ℝ)≤3/25) (by linarith only [hp] : 0≤p)
    linarith only [prod]
  have lower := mul_le_mul_of_nonneg_right coef (sub_nonneg.mpr hx)
  have square : 0≤(p-1)*m^(p-2)*(x-m)^2 := mul_nonneg
    (mul_nonneg (by linarith only [hp]) (Real.rpow_nonneg mPos.le _)) (sq_nonneg _)
  linarith only [raw,lower,square]

theorem activation_tail_gap {p : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (a : Fin 3→ℝ) (i k : Fin 3) (different : i≠k) (winner : |a k|≤|a i|) :
    (4/5:ℝ)*|a i|^(p-2)*(a k)^2≤activationWalshColumnGap p a ∧
      |a k|^p≤(5/4:ℝ)*activationWalshColumnGap p a := by
  have gap := activationWalshColumnGap_nonneg (by linarith only [hp]) a
  by_cases zero : |a k|=0
  · have hzero := abs_eq_zero.mp zero
    rw [hzero,abs_zero,Real.zero_rpow (by linarith only [hp] : p≠0)]
    simpa using And.intro gap (mul_nonneg (by norm_num : (0:ℝ)≤5/4) gap)
  have hk : 0 < |a k| := (abs_nonneg _).lt_of_ne' zero
  have third : ∀ i k : Fin 3, i≠k → ∃ l : Fin 3, i≠l ∧ k≠l := by decide
  obtain ⟨l,il,kl⟩ := third i k different
  have lower := walsh_power_overlap_lower (s:=a l) hp hpU (hk.trans_le winner) winner
  rw [←activationWalshColumnGap_order p a i k l different il kl] at lower
  have tail : |a k|^p≤|a i|^(p-2)*(a k)^2 := by
    calc
      _ = |a k|^(p-2)*|a k|^(2:ℝ) := by rw [←Real.rpow_add hk,sub_add_cancel]
      _ ≤ _ := by
        rw [Real.rpow_two,sq_abs]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) winner (by linarith only [hp])) (sq_nonneg _)
  exact ⟨lower,by linarith only [lower,tail]⟩

theorem activation_walsh_winners {p : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (P : PairSignMatrix)
    (gap : (∑ j, activationWalshColumnGap p (fun i => P i j))≤3/10000)
    (rLower : ∀ i, (1/3:ℝ)-7/250≤lpNorm p (P i)) :
    ∃ c : Equiv.Perm (Fin 3),
      (∀ i j, |P i (c j)|≤|P j (c j)|) ∧
      (∀ i, (3/10:ℝ)≤|P i (c i)|) := by
  classical
  have hp0 : 0<p := by linarith only [hp]
  let Q (j : Fin 3) := activationWalshColumnGap p (fun i => P i j)
  have Qnonneg (j : Fin 3) : 0≤Q j := activationWalshColumnGap_nonneg (by linarith only [hp]) _
  have max (j : Fin 3) : ∃ i : Fin 3, ∀ k, |P k j|≤|P i j| := by
    obtain ⟨i,_,bound⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => |P i j|) Finset.univ_nonempty
    exact ⟨i,fun k => bound k (Finset.mem_univ k)⟩
  choose w hmax using max
  have losing (i j : Fin 3) (h : w j≠i) : |P i j|^p≤(5/4:ℝ)*Q j :=
    (activation_tail_gap hp hpU (fun k => P k j) (w j) i h (hmax j i)).2
  have bound_on_subset (i : Fin 3) (J : Finset (Fin 3)) (h : ∀ j∈J, w j≠i) :
      (∑ j ∈ J, |P i j|^p)≤3/8000 := by
    calc
      _ ≤ ∑ j ∈ J, (5/4:ℝ)*Q j := Finset.sum_le_sum fun j hj => losing i j (h j hj)
      _ = (5/4:ℝ)*∑ j ∈ J,Q j := (Finset.mul_sum ..).symm
      _ ≤ (5/4:ℝ)*∑ j,Q j := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => Qnonneg j) (by norm_num)
      _ ≤ _ := by dsimp only [Q]; linarith only [gap]
  have surj : Function.Surjective w := by
    intro i
    by_contra! missing
    have small := bound_on_subset i Finset.univ (fun j _ => missing j)
    change powerSum p (P i)≤_ at small
    rw [powerSum_eq_lpNorm_rpow hp0] at small
    have big : (3/10:ℝ)^(3:ℝ)≤lpNorm p (P i)^p :=
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [hpU] : p≤3)).trans
        (Real.rpow_le_rpow (by norm_num) (by linarith only [rLower i]) hp0.le)
    norm_num [Real.rpow_natCast] at big
    linarith only [small,big]
  let c := (Equiv.ofBijective w ((Finite.injective_iff_surjective).2 surj |>.bijective_of_finite)).symm
  have inverse (i : Fin 3) : w (c i)=i := by exact c.symm_apply_apply i
  have loses_outside (i j : Fin 3) (h : j≠c i) : w j≠i := by
    intro own
    apply h
    apply (Finite.injective_iff_surjective.2 surj)
    exact own.trans (inverse i).symm
  refine ⟨c,fun i j => ?_,fun i => ?_⟩
  · simpa only [inverse] using hmax (c j) i
  let r := lpNorm p (P i)
  let m := |P i (c i)|
  have other := bound_on_subset i (Finset.univ.erase (c i)) (fun j hj => loses_outside i j (Finset.ne_of_mem_erase hj))
  have remove := Finset.sum_erase_add (s:=Finset.univ) (f:=fun j => |P i j|^p) (Finset.mem_univ (c i))
  change (∑ j ∈ Finset.univ.erase (c i),|P i j|^p)+m^p=powerSum p (P i) at remove
  rw [powerSum_eq_lpNorm_rpow hp0] at remove
  change _ + m^p = r^p at remove
  by_contra! small
  have hm : 0≤m := abs_nonneg _
  have cap := Real.rpow_le_rpow hm small.le hp0.le
  have rlo : (1/3:ℝ)-7/250≤r := rLower i
  have tangent := activation_power_tangent hp hpU (le_refl (3/10:ℝ))
    (by linarith only [rlo] : (3/10:ℝ)≤r)
  linarith only [remove,other,cap,tangent,rlo]


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem activation_fin_three_eq (f : Fin 3→ℝ) (i k l : Fin 3)
    (ik : i≠k) (il : i≠l) (kl : k≠l) : (∑ j,f j)=f i+f k+f l := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases k <;> fin_cases l <;> try simp_all <;> ring

/-- The tails of a winning column have small absolute mass and small total power. -/
theorem activation_walsh_winner_tails {p : ℝ} (hp : (27/10:ℝ)≤p) (hpU : p≤271/100)
    (a : Fin 3→ℝ) (i k l : Fin 3) (ik : i≠k) (il : i≠l) (kl : k≠l)
    (mLower : (3/10:ℝ)≤|a i|) (win : ∀ j, |a j|≤|a i|)
    (gap : activationWalshColumnGap p a ≤ 3/10000) :
    |a k|+|a l|≤4/125 ∧ |a k|^p+|a l|^p≤activationWalshColumnGap p a/6 := by
  let m := |a i|
  have hm : 0<m := by linarith only [mLower]
  have ref : (2/5:ℝ)≤(3/10:ℝ)^(3/4:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0:ℝ)≤2/5)
      (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)<4)).1
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤3/10),show (3/4:ℝ)*4=(3:ℝ) by norm_num]
    norm_num [Real.rpow_natCast]
  have pow : (2/5:ℝ)≤m^(p-2) := ref.trans <|
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith only [hpU] : p-2≤3/4)).trans <|
    Real.rpow_le_rpow (by norm_num) mLower (by linarith only [hp])
  have small (j : Fin 3) (different : i≠j) : |a j|≤m/8 := by
    have clip := (activation_tail_gap hp hpU a i j different (win j)).1
    have product := mul_le_mul_of_nonneg_right pow (sq_nonneg (a j))
    change (4/5:ℝ)*m^(p-2)*(a j)^2≤_ at clip
    have squared : (a j)^2≤(1/32:ℝ)^2 := by linarith only [gap,clip,product]
    rw [←sq_abs] at squared
    have abs_bound := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp squared
    linarith only [abs_bound,mLower]
  have ksmall := small k ik
  have lsmall := small l il
  have both := walsh_power_two_small_tails_lower hp hpU hm ksmall lsmall
  change (3/2:ℝ)*|a i|^(p-2)*((a k)^2+(a l)^2)≤_ at both
  rw [←activationWalshColumnGap_order p a i k l ik il kl] at both
  have square := mul_le_mul_of_nonneg_right pow (add_nonneg (sq_nonneg (a k)) (sq_nonneg (a l)))
  change (3/2:ℝ)*m^(p-2)*((a k)^2+(a l)^2)≤_ at both
  have combined : (|a k|+|a l|)^2≤2*((a k)^2+(a l)^2) := by
    have d := sq_nonneg (|a k|-|a l|)
    nlinarith only [d,sq_abs (a k),sq_abs (a l)]
  have abs_square : (|a k|+|a l|)^2≤(4/125:ℝ)^2 := by
    linarith only [combined,square,both,gap]
  have kt := small_tail_power_le hp hm ksmall
  have lt := small_tail_power_le hp hm lsmall
  refine ⟨(sq_le_sq₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).mp abs_square,?_⟩
  linarith only [kt,lt,both]


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem activation_walsh_cyclic_box {p : ℝ} (hp : criticalP≤p) (hpU : p≤271/100)
    (P : PairSignMatrix) (mass : endpointFourMass p P=1) (adverse : 1≤pairOrbitMass p P)
    (near : endpointWeightDeviation p P≤(3/250:ℝ)^2) :
    ∃ c : Equiv.Perm (Fin 3), ∃ s : Fin 3→Bool,
      RelativeCyclicBox 1 (79/100) (120787/100000) (39/50) (61/50)
        (transform (Equiv.refl _) c s (pairOrbitRow P)) := by
  classical
  have lo : (27/10:ℝ)≤p := by
    have anchor := ordinaryAnchor27095_lt_activation
    unfold criticalP at hp
    linarith only [hp,anchor]
  have hp0 : 0<p := by linarith only [lo]
  obtain ⟨gap,rTotal,rClose⟩ := activation_walsh_small_gap hp hpU P mass adverse near
  let r (i : Fin 3) := lpNorm p (P i)
  have rLower (i : Fin 3) : (1/3:ℝ)-7/250≤r i := by
    have closeness := (abs_le.mp (rClose i)).1
    dsimp only [r]
    linarith only [closeness,adverse]
  have rUpper (i : Fin 3) : r i≤73/200 := by
    have closeness := (abs_le.mp (rClose i)).2
    dsimp only [r]
    linarith only [closeness,rTotal]
  obtain ⟨c,maximum,mLower⟩ := activation_walsh_winners lo hpU P gap rLower
  let a (i j : Fin 3) := P i (c j)
  let m (i : Fin 3) := |a i i|
  let g (j : Fin 3) := activationWalshColumnGap p (fun i => a i j)
  have gtotal : (∑ j,g j)≤3/10000 := by
    unfold g a
    rw [Equiv.sum_comp c (fun j => activationWalshColumnGap p (fun i => P i j))]
    exact gap
  have gnonneg (j : Fin 3) : 0≤g j := activationWalshColumnGap_nonneg (by linarith only [lo]) _
  have gcap (j : Fin 3) : g j≤3/10000 :=
    (Finset.single_le_sum (fun k (_ : k∈Finset.univ) => gnonneg k) (Finset.mem_univ j)).trans gtotal
  have mr (i : Fin 3) : m i≤r i := by
    have h := norm_apply_le_lpNorm (show 1≤p by linarith only [lo]) (P i) (c i)
    simpa only [Real.norm_eq_abs,m,a,r] using h
  have mUpper (i : Fin 3) : m i≤73/200 := (mr i).trans (rUpper i)
  have third : ∀ i j : Fin 3, i≠j → ∃ k : Fin 3, i≠k ∧ j≠k := by decide
  have tails (j i k : Fin 3) (ji : j≠i) (jk : j≠k) (ik : i≠k) :
      |a i j|+|a k j|≤4/125 ∧ |a i j|^p+|a k j|^p≤g j/6 :=
    activation_walsh_winner_tails lo hpU (fun i => a i j) j i k ji jk ik (mLower j) (fun i => maximum i j) (gcap j)
  have tailcol (j : Fin 3) : (∑ i, if i=j then 0 else |a i j|^p)≤g j/6 := by
    obtain ⟨i,ji⟩ : ∃ i : Fin 3, j≠i := (by decide : ∀ j : Fin 3, ∃ i : Fin 3, j≠i) j
    obtain ⟨k,jk,ik⟩ := third j i ji
    rw [activation_fin_three_eq _ j i k ji jk ik]
    simpa only [if_pos rfl,if_true,if_neg ji.symm,if_neg jk.symm,zero_add] using (tails j i k ji jk ik).2
  have tailrow (i : Fin 3) : (∑ j, if i=j then 0 else |a i j|^p)=r i^p-m i^p := by
    have power : (∑ j, |a i j|^p)=r i^p := by
      unfold a r
      rw [Equiv.sum_comp c (fun j => |P i j|^p)]
      exact powerSum_eq_lpNorm_rpow hp0 (P i)
    have split (j : Fin 3) : |a i j|^p=(if i=j then m i^p else 0)+(if i=j then 0 else |a i j|^p) := by
      by_cases equal : i=j
      · subst j
        simp only [if_true,add_zero,m]
      · simp only [if_neg equal,zero_add]
    have separate : (∑ j, |a i j|^p) =
        (∑ j : Fin 3, if i=j then m i^p else 0) + (∑ j, if i=j then 0 else |a i j|^p) :=
      (Finset.sum_congr rfl fun j _ => split j).trans Finset.sum_add_distrib
    have main : (∑ j : Fin 3, if i=j then m i^p else 0)=m i^p := by simp
    rw [main] at separate
    linarith only [power,separate]
  have losses : (∑ i, (r i^p-m i^p))≤1/20000 := by
    simp_rw [←tailrow]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j,g j/6 := Finset.sum_le_sum fun j _ => tailcol j
      _ ≤ _ := by rw [←Finset.sum_div]; linarith only [gtotal]
  have tangent (i : Fin 3) := activation_power_tangent lo hpU (mLower i) (mr i)
  have deposit : (∑ i,m i)≥1-1/6000 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => tangent i
    rw [←Finset.mul_sum,Finset.sum_sub_distrib] at h
    change (3/10:ℝ)*(pairOrbitMass p P-∑ i,m i)≤∑ i,(r i^p-m i^p) at h
    linarith only [h,losses,adverse]
  have depositU : (∑ i,m i)≤1001/1000 :=
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => mr i).trans rTotal
  let s (j : Fin 3) := decide (0≤a j j)
  let σ (j : Fin 3) := signValue (s j)
  let Y := transform (Equiv.refl _) c s (pairOrbitRow P)
  have sign_magnitude (j : Fin 3) : σ j*a j j=m j := by
    by_cases nonnegative : 0≤a j j
    · simp [σ,s,signValue,nonnegative,m,abs_of_nonneg nonnegative]
    · simp [σ,s,signValue,nonnegative,m,abs_of_neg (lt_of_not_ge nonnegative)]
  have abs_sign (j : Fin 3) : |σ j|=1 := by
    unfold σ
    cases s j <;> norm_num [signValue]
  have entry (i j : Fin 3) : Y i j=σ j*((1/2)*(∑ k,a k j)-a i j) := by
    rw [Fin.sum_univ_three]
    rfl
  have symtails (j i k : Fin 3) (ji : j≠i) (jk : j≠k) (ik : i≠k) :
      |σ j*(a i j+a k j)|≤4/125 ∧ |σ j*(a k j-a i j)|≤4/125 := by
    simp only [abs_mul,abs_sign,one_mul]
    have cap := (tails j i k ji jk ik).1
    have difference := abs_add_le (a k j) (-a i j)
    rw [abs_neg,←sub_eq_add_neg,add_comm |a k j|] at difference
    exact ⟨(abs_add_le _ _).trans cap,difference.trans cap⟩
  have diag (j : Fin 3) : -397/2000≤Y j j ∧ Y j j≤ -67/500 := by
    obtain ⟨i,ji⟩ : ∃ i : Fin 3, j≠i := (by decide : ∀ j : Fin 3, ∃ i : Fin 3, j≠i) j
    obtain ⟨k,jk,ik⟩ := third j i ji
    rw [entry,activation_fin_three_eq _ j i k ji jk ik]
    have bb := abs_le.mp (symtails j i k ji jk ik).1
    constructor <;> nlinarith only [bb.1,bb.2,sign_magnitude j,mLower j,mUpper j]
  have off (i j : Fin 3) (ij : i≠j) : 67/500≤Y i j ∧ Y i j≤397/2000 := by
    obtain ⟨k,jk,ik⟩ := third j i ij.symm
    rw [entry,activation_fin_three_eq _ j i k ij.symm jk ik]
    have bb := abs_le.mp (symtails j i k ij.symm jk ik).2
    constructor <;> nlinarith only [bb.1,bb.2,sign_magnitude j,mLower j,mUpper j]
  have colsum (j i k : Fin 3) (ji : j≠i) (jk : j≠k) (ik : i≠k) : Y i j+Y k j=m j := by
    rw [entry,entry,activation_fin_three_eq _ j i k ji jk ik]
    nlinarith only [sign_magnitude j]
  have mean : averageOffDiagonal Y=(∑ i,m i)/6 := by
    rw [averageOffDiagonal,Fin.sum_univ_three]
    have c0 := colsum 0 1 2 (by decide) (by decide) (by decide)
    have c1 := colsum 1 0 2 (by decide) (by decide) (by decide)
    have c2 := colsum 2 0 1 (by decide) (by decide) (by decide)
    linarith only [c0,c1,c2]
  refine ⟨c,s,fun i j => ?_⟩
  by_cases same : i=j
  · subst i
    simp only [one_mul]
    have bounds := diag j
    constructor <;> linarith only [mean,deposit,depositU,bounds.1,bounds.2]
  · simp only [if_neg same,one_mul]
    have bounds := off i j same
    constructor <;> linarith only [mean,deposit,depositU,bounds.1,bounds.2]


end HlawkaSchatten.MiddlePrimal
end

theorem solution {p : ℝ} (hp : Real.log 3/Real.log (3/2)≤p) (hpU : p≤271/100)
    (P : PairSignMatrix)
    (mass : (∑ i, lpNorm p ((![-pairOrbitTotal P,pairOrbitRow P 0,pairOrbitRow P 1,pairOrbitRow P 2] :
      Fin 4 → Fin 3 → ℝ) i))=1)
    (adverse : 1≤pairOrbitMass p P)
    (near : (∑ i, (lpNorm p ((![-pairOrbitTotal P,pairOrbitRow P 0,pairOrbitRow P 1,pairOrbitRow P 2] :
      Fin 4 → Fin 3 → ℝ) i)-1/4)^2)≤(3/250:ℝ)^2) :
    ∃ c : Equiv.Perm (Fin 3), ∃ s : Fin 3→Bool,
      RelativeCyclicBox 1 (79/100) (120787/100000) (39/50) (61/50)
        (transform (Equiv.refl _) c s (pairOrbitRow P)) := by
  have normalized : endpointFourMass p P=1 := mass
  exact activation_walsh_cyclic_box hp hpU P normalized adverse
    (by simpa only [endpointWeightDeviation,normalized,div_one,endpointFourRows] using near)

#print axioms solution
