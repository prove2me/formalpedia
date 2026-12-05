-- Prove2me | solution 1 for Hlawka290.bridge_stationary_row_floor
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:17:10.970518+00:00
-- url     : https://prove2.me/submissions/50041801-cdd7-4e19-b334-799d9647ee25

import Definitions.hex_46.hex_b9.Def_Hlawka300BridgePositiveCyclicCommon
import Theorems.hex_5e.hex_85.Thm_Hlawka290_frame_300_bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

end HlawkaSchatten.DiagonalCutoff12

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]

end Deficit

end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction

end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6

end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section

end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section

end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4
end

section
/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p


/-- The residual at the optimal coefficient is minimal. -/
theorem powerResidual_min {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    powerResidual p v h (radialCoefficient p v h) ≤ powerResidual p v h a := by
  have hS := powerSum_pos (by linarith : 0 < p) hv
  rw [powerResidual_radial hp v h hv, powerResidual_eq hp]
  have hn := mul_nonneg hS.le (sq_nonneg (a - powerPair p v h / powerSum p v))
  have hmul : powerSum p v * (powerPair p v h / powerSum p v) = powerPair p v h :=
    mul_div_cancel₀ _ hS.ne'
  have hmul2 : powerSum p v * (powerPair p v h / powerSum p v) ^ 2 =
      powerPair p v h ^ 2 / powerSum p v := by field_simp
  nlinarith [congrArg (fun x : ℝ ↦ a * x) hmul]

/-- The norm Hessian is bounded by the power residual. -/
theorem normHessian_le_residual {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v h ≤ (p - 1) * powerSum p v ^ (1 / p - 1) * powerResidual p v h a := by
  exact mul_le_mul_of_nonneg_left (powerResidual_min hp v h hv a)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (powerSum_nonneg p v) _))


/-- The `(p-1)/p`-th power of the power sum root. -/
theorem powerSum_root_pred {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
  rw [powerSum_eq_lpNorm_rpow hp, ← Real.rpow_mul (lpNorm_nonneg p v),
    show p * (1 / p - 1) = -(p - 1) by field_simp; ring,
    Real.rpow_neg (lpNorm_nonneg p v)]

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction

end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate

end HlawkaSchatten.HessianCertificate
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι]

theorem powerQuad_le_norm_powers {p : ℝ} (hp : 2<p) (v h : ι → ℝ) :
    powerQuad p v h≤lpNorm p v^(p-2)*lpNorm p h^2 := by
  let a : ℝ := p/(p-2)
  let b : ℝ := p/2
  have hp₀ : 0<p := by linarith only [hp]
  have hsub : 0<p-2 := by linarith only [hp]
  have hb : 1<b := by dsimp [b]; linarith only [hp]
  have conj := Real.HolderConjugate.conjExponent hb
  have e : b/(b-1)=a := by
    dsimp [a,b]
    have h' : p/2-1≠0 := by linarith only [hp]
    field_simp [h',hsub.ne'] <;> ring
  change b.HolderConjugate (b/(b-1)) at conj
  rw [e] at conj
  let f (i : ι) := |v i|^(p-2)
  let g (i : ι) := (h i)^2
  have hf (i : ι) : |f i|^a=|v i|^p := by
    dsimp [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _)]
    rw [show (p-2)*a=p by dsimp [a]; field_simp [hsub.ne'] <;> ring]
  have hg (i : ι) : |g i|^b=|h i|^p := by
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs,←Real.rpow_two,←Real.rpow_mul (abs_nonneg _)]
    rw [show 2*b=p by dsimp [b]; ring]
  have H := Real.inner_le_Lp_mul_Lq Finset.univ f g conj.symm
  simp_rw [hf,hg] at H
  change powerQuad p v h≤powerSum p v^(1/a)*powerSum p h^(1/b) at H
  rw [powerSum_eq_lpNorm_rpow hp₀ v,powerSum_eq_lpNorm_rpow hp₀ h,
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (lpNorm_nonneg p h)] at H
  have ea : p*(1/a)=p-2 := by dsimp [a]; field_simp [hp₀.ne',hsub.ne'] <;> ring
  have eb : p*(1/b)=2 := by dsimp [b]; field_simp [hp₀.ne'] <;> ring
  simpa only [ea,eb,Real.rpow_two] using H

/-- A dimension-independent upper curvature bound for the real `p`-norm. -/
theorem normHessian_le_norm_sq_div {p : ℝ} (hp : 2<p) (v h : ι → ℝ) (hv : v≠0) :
    normHessian p v h≤(p-1)*lpNorm p h^2/lpNorm p v := by
  have hp₀ : 0<p := by linarith only [hp]
  have hn : 0<lpNorm p v := lpNorm_pos hp₀ hv
  have he : powerResidual p v h 0=powerQuad p v h := by
    rw [powerResidual_eq hp]
    ring
  have H := normHessian_le_residual hp v h hv 0
  rw [he,powerSum_root_pred hp₀] at H
  have hcoef : 0≤(p-1)*(lpNorm p v^(p-1))⁻¹ := by
    exact mul_nonneg (by linarith only [hp]) (inv_nonneg.mpr (Real.rpow_nonneg hn.le _))
  refine H.trans ((mul_le_mul_of_nonneg_left (powerQuad_le_norm_powers hp v h) hcoef).trans_eq ?_)
  have hpow : lpNorm p v^(p-1)=lpNorm p v^(p-2)*lpNorm p v := by
    calc
      _ = lpNorm p v^((p-2)+1) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hn,Real.rpow_one]
  rw [hpow]
  field_simp [hn.ne',(Real.rpow_pos_of_pos hn (p-2)).ne'] <;> ring

private theorem reciprocal_chord {A B t : ℝ} (hB : 0≤B) (hAB : B<A)
    (ht₀ : 0≤t) (ht₁ : t≤1) :
    1/(A-t*B)≤1/A+(1/(A-B)-1/A)*t := by
  have ha := hB.trans_lt hAB
  have hd := sub_pos.mpr hAB
  have htd : 0<A-t*B := hd.trans_le (by linarith only [mul_le_of_le_one_left hB ht₁])
  have eq : 1/A+(1/(A-B)-1/A)*t-1/(A-t*B)=
      t*(1-t)*B^2/(A*(A-B)*(A-t*B)) := by
    have htd' : A-B*t≠0 := by simpa only [mul_comm B t] using htd.ne'
    rw [mul_comm t B]
    field_simp [ha.ne',hd.ne',htd'] <;> ring
  have ht : 0≤t*(1-t)*B^2/(A*(A-B)*(A-t*B)) := by positivity
  linarith only [eq,ht]

/-- Taylor upper bound using an affine majorant for the reciprocal norm on the line. -/
theorem lpNorm_taylor_secant_upper {p : ℝ} (hp : 2<p) (v h : ι → ℝ)
    (hh : lpNorm p h<lpNorm p v) :
    lpNorm p (v+h)≤lpNorm p v+normSlope p v h+
      (p-1)*lpNorm p h^2*(1/(3*lpNorm p v)+1/(6*(lpNorm p v-lpNorm p h))) := by
  let A := lpNorm p v
  let B := lpNorm p h
  let C := (p-1)*B^2
  have hp₁ : 1<p := by linarith only [hp]
  have hp₀ : 0<p := by linarith only [hp]
  have hB : 0≤B := lpNorm_nonneg _ _
  have hA : 0<A := hB.trans_lt hh
  have hAB : 0<A-B := sub_pos.mpr hh
  have hC : 0≤C := mul_nonneg (by linarith only [hp]) (sq_nonneg _)
  have hLo (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : A-t*B≤lpNorm p (v+t•h) := by
    have hTriangle := lpNorm_add hp₁.le (v+t•h) (-(t•h))
    have eq : (v+t•h)+-(t•h)=v := by abel
    rw [eq,lpNorm_neg,lpNorm_smul hp₀,abs_of_nonneg ht.1] at hTriangle
    change A≤lpNorm p (v+t•h)+t*B at hTriangle
    linarith only [hTriangle]
  have hPositive (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : 0<A-t*B :=
    hAB.trans_le (by linarith only [mul_le_of_le_one_left hB ht.2])
  have hNonzero (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : v+t•h≠0 := by
    intro eq
    have h := hLo t ht
    rw [eq,lpNorm_zero hp₀] at h
    exact (hPositive t ht).not_ge h
  have hUpper (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      normHessian p (v+t•h) h≤C/A+C*(1/(A-B)-1/A)*t := by
    have h₀ := normHessian_le_norm_sq_div hp (v+t•h) h (hNonzero t ht)
    change normHessian p (v+t•h) h≤C/lpNorm p (v+t•h) at h₀
    have hInv := (one_div_le_one_div_of_le (hPositive t ht) (hLo t ht)).trans
      (reciprocal_chord (A:=A) (B:=B) hB hh ht.1 ht.2)
    have h₁ := mul_le_mul_of_nonneg_left hInv hC
    have eq : C*(1/A+(1/(A-B)-1/A)*t)=C/A+C*(1/(A-B)-1/A)*t := by ring
    rw [eq] at h₁
    exact h₀.trans (by simpa only [div_eq_mul_inv,one_mul] using h₁)
  have H := HlawkaSchatten.Threshold.taylor_lower_of_linear_curvature
    (m:= -(C/A)) (c:=C*(1/(A-B)-1/A))
    (fun t ht => (hasDerivAt_lpNorm_line hp₁ v h t (hNonzero t ht)).neg)
    (fun t ht => (hasDerivAt_normSlope_line hp v h t (hNonzero t ht)).neg)
    (fun t ht => by linarith only [hUpper t ht])
  simp only [Pi.neg_apply,zero_smul,add_zero,one_smul] at H
  have eq : C/A/2+(C*(1/(A-B)-1/A))/6=C*(1/(3*A)+1/(6*(A-B))) := by
    field_simp [hA.ne',hAB.ne'] <;> ring
  change lpNorm p (v+h)≤A+normSlope p v h+C*(1/(3*A)+1/(6*(A-B)))
  linarith only [H,eq]

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι]

theorem lpNorm_tangent_lower {p : ℝ} (hp : 1<p) (v h : ι → ℝ) (hv : v≠0) :
    lpNorm p v+normSlope p v h≤lpNorm p (v+h) := by
  let f (t : ℝ) := lpNorm p (v+t•h)
  have hConv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    have combine : v+(a*x+b*y)•h=a•(v+x•h)+b•(v+y•h) := by
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have h := congrArg (fun u : ℝ => u*v i) hab
      nlinarith only [h]
    change lpNorm p (v+(a*x+b*y)•h)≤a*lpNorm p (v+x•h)+b*lpNorm p (v+y•h)
    rw [combine]
    exact (convexOn_lpNorm hp.le).2 (Set.mem_univ (v+x•h)) (Set.mem_univ (v+y•h)) ha hb hab
  have hDeriv : HasDerivAt f (normSlope p v h) 0 := by
    simpa only [f,zero_smul,add_zero] using
      hasDerivAt_lpNorm_line hp v h 0 (by simpa only [zero_smul,add_zero] using hv)
  have H := hConv.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ)) zero_lt_one hDeriv
  simp only [slope_def_field,sub_zero,div_one,f,zero_smul,one_smul,add_zero] at H
  linarith only [H]

end HlawkaSchatten.DiagonalConstruction
end

section
namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem pair_orbit_cost_eq_deficit {p K : ℝ} (P : PairSignMatrix) :
    hlawkaDeficit p K (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)=
      pairOrbitCost p (2*K-1) P-K*(lpNorm p (P 0)+lpNorm p (P 1)+lpNorm p (P 2)) := by
  have hT : pairOrbitRow P 0+pairOrbitRow P 1+pairOrbitRow P 2=pairOrbitTotal P := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h12 : pairOrbitRow P 1+pairOrbitRow P 2=P 0 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h02 : pairOrbitRow P 0+pairOrbitRow P 2=P 1 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  have h01 : pairOrbitRow P 0+pairOrbitRow P 1=P 2 := by
    ext j
    simp [pairOrbitRow,pairOrbitTotal,smul_eq_mul]
    ring
  unfold hlawkaDeficit pairOrbitCost
  rw [hT,h12,h02,h01]
  ring

end HlawkaSchatten.DiagonalConstruction
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem pairOrbitStationary_at_minimum {p K κ d : ℝ} {P : PairSignMatrix}
    (cost : pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P)
    (minimum : ∀ Q,κ*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q) (Z : PairSignMatrix)
    (derive : HasDerivAt (fun r : ℝ ↦ pairOrbitCost p (2*K-1) (P+r • Z)-
      κ*pairOrbitMass p (P+r • Z)) d 0) : d=0 := by
  let f := fun r : ℝ ↦ pairOrbitCost p (2*K-1) (P+r • Z)-κ*pairOrbitMass p (P+r • Z)
  have hmin : IsMinOn f univ 0 := by
    apply isMinOn_iff.mpr
    intro r _
    have positive := sub_nonneg.mpr (minimum (P+r • Z))
    simpa only [f,zero_smul,add_zero,cost,sub_self] using positive
  exact (hmin.isLocalMin (by simp)).hasDerivAt_eq_zero derive

end HlawkaSchatten.DiagonalConstruction
end

section
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

private theorem pairOrbitTotal_line (P D : PairSignMatrix) (t : ℝ) :
    pairOrbitTotal (P+t • D)=pairOrbitTotal P+t • pairOrbitTotal D := by
  ext j
  simp only [pairOrbitTotal,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem pairOrbitRow_line (P D : PairSignMatrix) (t : ℝ) (r : Fin 3) :
    pairOrbitRow (P+t • D) r=pairOrbitRow P r+t • pairOrbitRow D r := by
  unfold pairOrbitRow
  rw [pairOrbitTotal_line]
  ext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem pair_slope_zero (p : ℝ) (v : Fin 3 → ℝ) : normSlope p v 0=0 := by
  simp [normSlope,powerPair]

/-- The pair-normalized minimum imposes fixed-coefficient gradient equations in each physical row. -/
theorem pairOrbitStationary_row_at_minimum {p K κ : ℝ} (hp : 1<p) {P : PairSignMatrix}
    (cost : pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P)
    (minimum : ∀ Q,κ*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q)
    (hT : pairOrbitTotal P≠0) (hRows : ∀ r,pairOrbitRow P r≠0) (hPairs : ∀ r,P r≠0)
    (i : Fin 3) (e : Fin 3 → ℝ) :
    (2*K-1)*normSlope p (pairOrbitRow P i) e+normSlope p (pairOrbitTotal P) e =
      κ*∑ r : Fin 3, if r=i then 0 else normSlope p (P r) e := by
  let D : PairSignMatrix := fun r ↦ if r=i then 0 else e
  have hDT : pairOrbitTotal D=e := by
    funext j
    change (1/2:ℝ)*(D 0 j+D 1 j+D 2 j)=e j
    fin_cases i
    · change (1/2:ℝ)*(0+e j+e j)=e j
      ring
    · change (1/2:ℝ)*(e j+0+e j)=e j
      ring
    · change (1/2:ℝ)*(e j+e j+0)=e j
      ring
  have hDR (r : Fin 3) : pairOrbitRow D r=(if r=i then e else 0) := by
    by_cases hr : r=i <;> simp [pairOrbitRow,hDT,D,hr]
  have dT : HasDerivAt (fun s : ℝ ↦ lpNorm p (pairOrbitTotal (P+s • D)))
      (normSlope p (pairOrbitTotal P) e) 0 := by
    simpa only [pairOrbitTotal_line,hDT,zero_smul,add_zero] using
      hasDerivAt_lpNorm_line hp (pairOrbitTotal P) e 0 (by simpa using hT)
  have dR (r : Fin 3) : HasDerivAt (fun s : ℝ ↦ lpNorm p (pairOrbitRow (P+s • D) r))
      (normSlope p (pairOrbitRow P r) (pairOrbitRow D r)) 0 := by
    simpa only [pairOrbitRow_line,zero_smul,add_zero] using
      hasDerivAt_lpNorm_line hp (pairOrbitRow P r) (pairOrbitRow D r) 0 (by simpa using hRows r)
  have dP (r : Fin 3) : HasDerivAt (fun s : ℝ ↦ lpNorm p ((P+s • D) r))
      (normSlope p (P r) (D r)) 0 := by
    simpa only [Pi.add_apply,Pi.smul_apply,zero_smul,add_zero] using
      hasDerivAt_lpNorm_line hp (P r) (D r) 0 (by simpa using hPairs r)
  have derivative := ((((dR 0).add (dR 1)).add (dR 2)).const_mul (2*K-1)).add dT
  have pairDerivative := (((dP 0).add (dP 1)).add (dP 2)).const_mul κ
  have dCost : HasDerivAt (fun s : ℝ ↦ pairOrbitCost p (2*K-1) (P+s • D)) _
      0 := derivative
  have massExpansion : (fun s : ℝ ↦ κ*pairOrbitMass p (P+s • D)) =
      (fun s ↦ κ*(lpNorm p ((P+s • D) 0)+lpNorm p ((P+s • D) 1)+lpNorm p ((P+s • D) 2))) := by
    funext s
    rw [pairOrbitMass,Fin.sum_univ_three]
  have dMass : HasDerivAt (fun s : ℝ ↦ κ*pairOrbitMass p (P+s • D))
      (κ*(normSlope p (P 0) (D 0)+normSlope p (P 1) (D 1)+normSlope p (P 2) (D 2))) 0 := by
    rw [massExpansion]
    exact pairDerivative
  have zero := pairOrbitStationary_at_minimum cost minimum D (dCost.sub dMass)
  let rowSlope (r : Fin 3) := normSlope p (pairOrbitRow P r) (pairOrbitRow D r)
  have rowSum : rowSlope 0+rowSlope 1+rowSlope 2=normSlope p (pairOrbitRow P i) e := by
    rw [←Fin.sum_univ_three rowSlope, Finset.sum_eq_single i]
    · simp only [rowSlope,hDR,if_true]
    · intro r _ hr
      simp only [rowSlope,hDR,if_neg hr,pair_slope_zero]
    · simp
  let pairSlope (r : Fin 3) := normSlope p (P r) (D r)
  have pairSum : pairSlope 0+pairSlope 1+pairSlope 2=
      ∑ r : Fin 3, if r=i then 0 else normSlope p (P r) e := by
    rw [←Fin.sum_univ_three pairSlope]
    apply Finset.sum_congr rfl
    intro r _
    change normSlope p (P r) (if r=i then 0 else e)=_
    split_ifs <;> simp only [pair_slope_zero]
  change (2*K-1)*(rowSlope 0+rowSlope 1+rowSlope 2)+normSlope p (pairOrbitTotal P) e-
    κ*(pairSlope 0+pairSlope 1+pairSlope 2)=0 at zero
  rw [rowSum, pairSum] at zero
  exact sub_eq_zero.mp zero

end HlawkaSchatten.DiagonalConstruction
end

section
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

noncomputable def pairMinimumGradient (p : ℝ) (v : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  if 0≤v j then (|v j|/lpNorm p v)^(p-1) else -((|v j|/lpNorm p v)^(p-1))

theorem normSlope_coordinate_eq_pairMinimumGradient {p : ℝ} (hp : 1<p)
    {v : Fin 3 → ℝ} (hv : v≠0) (j : Fin 3) :
    normSlope p v (fun l ↦ if l=j then 1 else 0)=pairMinimumGradient p v j := by
  have hp₀ := zero_lt_one.trans hp
  have hN := lpNorm_pos hp₀ hv
  have hProd : p*(1/p-1)=1-p := by field_simp
  have hPow : |v j|^(p-2)*|v j|=|v j|^(p-1) := by
    rw [show p-1=(p-2)+1 by ring, Real.rpow_add' (abs_nonneg _) (by linarith only [hp]),
      Real.rpow_one]
  have hTerm : powerPair p v (fun l ↦ if l=j then 1 else 0)=|v j|^(p-2)*v j := by
    unfold powerPair
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  rw [normSlope,hTerm,powerSum_eq_lpNorm_rpow hp₀,←Real.rpow_mul hN.le,hProd]
  unfold pairMinimumGradient
  split_ifs with hSign <;> rw [Real.div_rpow (abs_nonneg _) hN.le,div_eq_mul_inv,
    ←Real.rpow_neg hN.le,show -(p-1)=1-p by ring]
  · have signed : |v j|^(p-2)*v j=|v j|^(p-1) := by
      calc
        _ = |v j|^(p-2)*|v j| := by rw [abs_of_nonneg hSign]
        _ = _ := hPow
    rw [signed]
    ring
  · have hvEq : v j= -|v j| := by rw [abs_of_neg (lt_of_not_ge hSign),neg_neg]
    have signed : |v j|^(p-2)*v j= -(|v j|^(p-1)) := by
      calc
        _ = |v j|^(p-2)*(-|v j|) := congrArg (fun x ↦ |v j|^(p-2)*x) hvEq
        _ = _ := by rw [mul_neg,hPow]
    rw [signed]
    ring

theorem pairOrbitStationary_coordinate_at_minimum {p K κ : ℝ} (hp : 1<p) (hK : 1<K) {P : PairSignMatrix}
    (cost : pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P)
    (minimum : ∀ Q,κ*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q)
    (hT : pairOrbitTotal P≠0) (hRows : ∀ r,pairOrbitRow P r≠0) (hPairs : ∀ r,P r≠0)
    (i j : Fin 3) :
    pairMinimumGradient p (pairOrbitRow P i) j =
      κ/(2*K-1)*(∑ r : Fin 3,if r=i then 0 else pairMinimumGradient p (P r) j)-
      1/(2*K-1)*pairMinimumGradient p (pairOrbitTotal P) j := by
  have stationary := pairOrbitStationary_row_at_minimum hp cost minimum hT hRows hPairs i
    (fun l ↦ if l=j then 1 else 0)
  simp only [normSlope_coordinate_eq_pairMinimumGradient hp (hRows i),
    normSlope_coordinate_eq_pairMinimumGradient hp hT,
    normSlope_coordinate_eq_pairMinimumGradient hp (hPairs _)] at stationary
  have hDen : 2*K-1≠0 := ne_of_gt (by linarith only [hK])
  field_simp [hDen]
  linarith only [stationary]

end HlawkaSchatten.DiagonalConstruction
end

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem pairOrbit_total_eq (P : PairSignMatrix) : total (pairOrbitRow P)=pairOrbitTotal P := by
  rw [total_eq]
  ext j
  simp only [pairOrbitRow,pairOrbitTotal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem pairOrbit_pair_eq (P : PairSignMatrix) (i : Fin 3) : pair (pairOrbitRow P) i=P i := by
  rw [pair,pairOrbit_total_eq,pairOrbitRow,sub_sub_cancel]

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.MiddlePrimal
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 3500000

private theorem stationaryRow_slope_neg {ι : Type*} [Fintype ι] (p : ℝ) (v w : ι → ℝ) :
    normSlope p v (-w) = -normSlope p v w := by
  simp only [normSlope, powerPair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private theorem stationaryRow_slope_self {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 < p)
    {v : ι → ℝ} (hv : v ≠ 0) : normSlope p v v = lpNorm p v := by
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hv
  have same : powerPair p v v = powerSum p v := by
    unfold powerPair powerSum
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_two, ← sq_abs]
    rw [show |v i| ^ (2 : ℕ) = |v i| ^ (2 : ℝ) by norm_num]
    rw [← Real.rpow_add' (abs_nonneg _) (by linarith : p - 2 + (2 : ℝ) ≠ 0)]
    congr 1
    ring
  rw [normSlope, same, powerSum_eq_lpNorm_rpow hp₀, ← Real.rpow_mul hN.le]
  rw [show p*(1/p-1) = 1-p by field_simp <;> ring, ← Real.rpow_add hN,
    show 1-p+p = 1 by ring, Real.rpow_one]

/-- At a stationary row, only the total norm contributes to the reverse Taylor loss. -/
private theorem stationaryRow_reverse_deficit_of_slope {ι : Type*} [Fintype ι]
    {p K κ : ℝ} (hp : 2 < p) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ K) (x y z : ι → ℝ)
    (hy : x+y ≠ 0) (hz : x+z ≠ 0) (hTx : lpNorm p x < lpNorm p (x+y+z))
    (cost : (2*K-1)*(lpNorm p x+lpNorm p y+lpNorm p z)+lpNorm p (x+y+z) =
      κ*(lpNorm p (x+y)+lpNorm p (x+z)+lpNorm p (y+z)))
    (slope : (2*K-1)*lpNorm p x+normSlope p (x+y+z) x =
      κ*(normSlope p (x+y) x+normSlope p (x+z) x)) :
    (K-1)*(lpNorm p y+lpNorm p z-lpNorm p (y+z)) ≤
      (p-1)*lpNorm p x^2*(1/(3*lpNorm p (x+y+z))+1/(6*(lpNorm p (x+y+z)-lpNorm p x))) := by
  let S := lpNorm p (y+z)
  let X := lpNorm p x
  let Y := lpNorm p y+lpNorm p z
  let T := lpNorm p (x+y+z)
  have hp₁ : 1 < p := by linarith
  have hY : 0 ≤ Y := add_nonneg (lpNorm_nonneg _ _) (lpNorm_nonneg _ _)
  have hS : 0 ≤ S := lpNorm_nonneg _ _
  have hReverse := lpNorm_taylor_secant_upper hp (x+y+z) (-x) (by simpa only [lpNorm_neg] using hTx)
  rw [show x+y+z+-x=y+z by abel, lpNorm_neg, stationaryRow_slope_neg] at hReverse
  change S ≤ T-normSlope p (x+y+z) x+
    (p-1)*X^2*(1/(3*T)+1/(6*(T-X))) at hReverse
  have hStepY := lpNorm_tangent_lower hp₁ (x+y) (-x) hy
  have hStepZ := lpNorm_tangent_lower hp₁ (x+z) (-x) hz
  rw [show x+y+-x=y by abel, stationaryRow_slope_neg] at hStepY
  rw [show x+z+-x=z by abel, stationaryRow_slope_neg] at hStepZ
  have hPair := mul_le_mul_of_nonneg_left (add_le_add hStepY hStepZ) hκ₀
  have hMass := mul_le_mul_of_nonneg_right hκ (add_nonneg hY hS)
  change (2*K-1)*(X+lpNorm p y+lpNorm p z)+T =
    κ*(lpNorm p (x+y)+lpNorm p (x+z)+S) at cost
  change (2*K-1)*X+normSlope p (x+y+z) x =
    κ*(normSlope p (x+y) x+normSlope p (x+z) x) at slope
  change (K-1)*(Y-S) ≤ (p-1)*X^2*(1/(3*T)+1/(6*(T-X)))
  dsimp only [Y] at hMass ⊢
  nlinarith only [cost, slope, hReverse, hPair, hMass]

/-- Reverse Taylor inequality at an actual pair minimum. -/
theorem pairOrbit_stationary_row_reverse_deficit {p K κ : ℝ} {P : PairSignMatrix}
    (hp : 2 < p) (hK : 1 < K)
    (state : GlobalPairFailure p K κ P) (hT : pairOrbitTotal P ≠ 0)
    (hRows : ∀ j, pairOrbitRow P j ≠ 0) (hPairs : ∀ j, P j ≠ 0)
    (i : Fin 3) (small : lpNorm p (pairOrbitRow P i) < lpNorm p (pairOrbitTotal P)) :
    (K-1)*((∑ j, lpNorm p (pairOrbitRow P j))-lpNorm p (pairOrbitRow P i)-lpNorm p (P i)) ≤
      (p-1)*lpNorm p (pairOrbitRow P i)^2*
        (1/(3*lpNorm p (pairOrbitTotal P))+1/(6*(lpNorm p (pairOrbitTotal P)-lpNorm p (pairOrbitRow P i)))) := by
  let R := pairOrbitRow P
  have hp₁ : 1 < p := by linarith
  have hCpos : 0 ≤ 2*K-1 := by linarith only [hK]
  have hκ₀ : 0 ≤ κ := by
    have costN : 0 ≤ pairOrbitCost p (2*K-1) P := by
      unfold pairOrbitCost
      exact add_nonneg (mul_nonneg hCpos
        (add_nonneg (add_nonneg (lpNorm_nonneg _ _) (lpNorm_nonneg _ _)) (lpNorm_nonneg _ _)))
        (lpNorm_nonneg _ _)
    rw [state.cost] at costN
    by_contra! hn
    exact (not_lt_of_ge costN) (mul_neg_of_neg_of_pos hn state.mass)
  have hκ : κ ≤ K := by
    have neg := state.negative
    change hlawkaDeficit p K (R 0) (R 1) (R 2) < 0 at neg
    rw [pair_orbit_cost_eq_deficit, state.cost] at neg
    have strict : κ*pairOrbitMass p P < K*pairOrbitMass p P := by
      apply sub_neg.mp
      simpa only [pairOrbitMass, Fin.sum_univ_three] using neg
    by_contra! bad
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right bad.le state.mass.le)) strict
  have total012 : R 0+R 1+R 2 = pairOrbitTotal P := by
    ext n; simp [R, pairOrbitRow, pairOrbitTotal, smul_eq_mul]; ring
  have pair12 : R 1+R 2 = P 0 := by
    ext n; simp [R, pairOrbitRow, pairOrbitTotal, smul_eq_mul]; ring
  have pair02 : R 0+R 2 = P 1 := by
    ext n; simp [R, pairOrbitRow, pairOrbitTotal, smul_eq_mul]; ring
  have pair01 : R 0+R 1 = P 2 := by
    ext n; simp [R, pairOrbitRow, pairOrbitTotal, smul_eq_mul]; ring
  have cost : (2*K-1)*(∑ j, lpNorm p (R j))+lpNorm p (pairOrbitTotal P) =
      κ*(∑ j, lpNorm p (P j)) := by
    simpa only [pairOrbitCost, pairOrbitMass, R, Fin.sum_univ_three] using state.cost
  have oneRow (i j l : Fin 3)
      (totalEq : R i+R j+R l = pairOrbitTotal P) (pairI : R j+R l = P i)
      (pairJ : R i+R l = P j) (pairL : R i+R j = P l)
      (rowSum : (∑ a, lpNorm p (R a)) = lpNorm p (R i)+lpNorm p (R j)+lpNorm p (R l))
      (pairSum : (∑ a, lpNorm p (P a)) = lpNorm p (P l)+lpNorm p (P j)+lpNorm p (P i))
      (slopeSum : (∑ a, if a=i then 0 else normSlope p (P a) (R i)) =
        normSlope p (P l) (R i)+normSlope p (P j) (R i))
      (small : lpNorm p (R i) < lpNorm p (pairOrbitTotal P)) :
      (K-1)*((∑ a, lpNorm p (R a))-lpNorm p (R i)-lpNorm p (P i)) ≤
        (p-1)*lpNorm p (R i)^2*
          (1/(3*lpNorm p (pairOrbitTotal P))+1/(6*(lpNorm p (pairOrbitTotal P)-lpNorm p (R i)))) := by
    have radial := pairOrbitStationary_row_at_minimum hp₁ state.cost state.minimum hT hRows hPairs i (R i)
    rw [stationaryRow_slope_self hp (hRows i), slopeSum] at radial
    have reverse := stationaryRow_reverse_deficit_of_slope hp hκ₀ hκ (R i) (R j) (R l)
      (by rw [pairL]; exact hPairs l) (by rw [pairJ]; exact hPairs j)
      (by simpa only [totalEq] using small)
      (by rw [totalEq, pairL, pairJ, pairI, ←rowSum, ←pairSum]; exact cost)
      (by rw [totalEq, pairL, pairJ]; exact radial)
    rw [totalEq, pairI] at reverse
    rw [show (∑ a, lpNorm p (R a))-lpNorm p (R i)-lpNorm p (P i) =
      lpNorm p (R j)+lpNorm p (R l)-lpNorm p (P i) by rw [rowSum]; ring]
    exact reverse
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases i
  · exact oneRow 0 1 2 total012 pair12 pair02 pair01
      (by rw [Fin.sum_univ_three]) (by rw [Fin.sum_univ_three]; ring)
      (by simp [Fin.sum_univ_three, Ne.symm h01, Ne.symm h02]; ring) small
  · exact oneRow 1 2 0 (by rw [←total012]; abel) (by rw [add_comm]; exact pair02)
      (by rw [add_comm]; exact pair01) pair12
      (by rw [Fin.sum_univ_three]; ring) (by rw [Fin.sum_univ_three]; ring)
      (by simp [Fin.sum_univ_three, h01, Ne.symm h12]) small
  · exact oneRow 2 0 1 (by rw [←total012]; abel) pair01
      (by rw [add_comm]; exact pair12) (by rw [add_comm]; exact pair02)
      (by rw [Fin.sum_univ_three]; ring) (by rw [Fin.sum_univ_three]; ring)
      (by simp [Fin.sum_univ_three, h02, h12]; ring) small

/-- Quantitative row floor at a global pair minimum, with no raw directional certificate. -/
theorem pairOrbit_stationary_row_floor {p K κ k q r pUpper : ℝ} {P : PairSignMatrix}
    (hp : 2 < p) (hpU : p ≤ pUpper) (hk : 1 < k) (hK : k ≤ K)
    (hq : 0 < q) (hr₀ : 0 ≤ r) (hr : r < 1/2)
    (hmargin : (pUpper-1)*r^2*(1/(3*(1-r))+1/(6*(1-2*r))) <
      (k-1)*((1-r)/q-r-1))
    (state : GlobalPairFailure p K κ P) (hT : pairOrbitTotal P ≠ 0)
    (hRows : ∀ j, pairOrbitRow P j ≠ 0) (hPairs : ∀ j, P j ≠ 0)
    (hCap : lpNorm p (pairOrbitTotal P) ≤ q*(∑ j, lpNorm p (pairOrbitRow P j)))
    (i : Fin 3) : r*lpNorm p (P i) ≤ lpNorm p (pairOrbitRow P i) := by
  let S := lpNorm p (P i)
  let X := lpNorm p (pairOrbitRow P i)
  let M := ∑ j, lpNorm p (pairOrbitRow P j)
  let T := lpNorm p (pairOrbitTotal P)
  let d := 1/(3*(1-r))+1/(6*(1-2*r))
  let c := (1-r)/q-r-1
  have hp₁ : 1 < p := by linarith
  have hp₀ : 0 < p := by linarith
  have hS : 0 < S := lpNorm_pos hp₀ (hPairs i)
  have hX : 0 ≤ X := lpNorm_nonneg _ _
  have hr₁ : 0 < 1-r := by linarith
  have hr₂ : 0 < 1-2*r := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hpU₁ : 0 ≤ pUpper-1 := by linarith
  have hc : 0 < c := by
    by_contra! bad
    have hpen : 0 ≤ (pUpper-1)*r^2*d := by positivity
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k-1) bad))
      (hpen.trans_lt hmargin)
  by_contra! small
  change X < r*S at small
  have hTlo : S ≤ T+X := by
    have h := lpNorm_add hp₁.le (pairOrbitTotal P) (-pairOrbitRow P i)
    rw [show pairOrbitTotal P+-pairOrbitRow P i=P i by rw [pairOrbitRow]; abel, lpNorm_neg] at h
    exact h
  have hTmin : (1-r)*S ≤ T := by nlinarith only [hTlo, small]
  have hTxmin : (1-2*r)*S ≤ T-X := by nlinarith only [hTlo, small]
  have hTa : 0 < (1-r)*S := mul_pos hr₁ hS
  have hTb : 0 < (1-2*r)*S := mul_pos hr₂ hS
  have hTx : X < T := by linarith only [hTxmin, hTb]
  have hDeficit : (K-1)*(M-X-S) ≤ (p-1)*X^2*(1/(3*T)+1/(6*(T-X))) :=
    pairOrbit_stationary_row_reverse_deficit hp (hk.trans_le hK) state hT hRows hPairs i hTx
  have hSum : c*S ≤ M-X-S := by
    have weighted : (1-r)*S ≤ q*(M) := hTmin.trans hCap
    have divided : ((1-r)/q)*S ≤ M := by
      rw [show ((1-r)/q)*S=((1-r)*S)/q by ring]
      exact (div_le_iff₀ hq).mpr (by simpa only [mul_comm q] using weighted)
    dsimp only [c]
    nlinarith only [divided, small]
  have hLower : ((k-1)*c)*S ≤ (K-1)*(M-X-S) := calc
    _ = (k-1)*(c*S) := by ring
    _ ≤ (K-1)*(c*S) := mul_le_mul_of_nonneg_right (sub_le_sub_right hK 1) (mul_nonneg hc.le hS.le)
    _ ≤ (K-1)*(M-X-S) := mul_le_mul_of_nonneg_left hSum (by linarith only [hk, hK])
  have hInvA : 1/(3*T) ≤ 1/(3*((1-r)*S)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hTmin (by norm_num))
  have hInvB : 1/(6*(T-X)) ≤ 1/(6*((1-2*r)*S)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hTxmin (by norm_num))
  have hInvEq : 1/(3*((1-r)*S))+1/(6*((1-2*r)*S)) = d/S := by
    dsimp [d]
    field_simp [hS.ne', hr₁.ne', hr₂.ne'] <;> ring
  have hInv : 1/(3*T)+1/(6*(T-X)) ≤ d/S := hInvEq ▸ add_le_add hInvA hInvB
  have hTop : (p-1)*X^2*(1/(3*T)+1/(6*(T-X))) ≤ ((pUpper-1)*r^2*d)*S := calc
    _ ≤ (p-1)*X^2*(d/S) := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ ≤ (pUpper-1)*(r*S)^2*(d/S) := by gcongr
    _ = _ := by field_simp [hS.ne'] <;> ring
  exact (not_lt_of_ge (hLower.trans (hDeficit.trans hTop)))
    (mul_lt_mul_of_pos_right hmargin hS)

theorem pairOrbit_stationary_row_floor300 {p K κ : ℝ} {P : PairSignMatrix}
    (hp : 2 < p) (hpU : p ≤ 31/10) (hK : (27331/25000 : ℝ) ≤ K)
    (state : GlobalPairFailure p K κ P) (hT : pairOrbitTotal P ≠ 0)
    (hRows : ∀ j, pairOrbitRow P j ≠ 0) (hPairs : ∀ j, P j ≠ 0)
    (hCap : lpNorm p (pairOrbitTotal P) ≤ (841767/1000000)*(∑ j, lpNorm p (pairOrbitRow P j)))
    (i : Fin 3) : (63/1000)*lpNorm p (P i) ≤ lpNorm p (pairOrbitRow P i) :=
  pairOrbit_stationary_row_floor hp hpU (by norm_num : (1 : ℝ) < 27331/25000) hK
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) state hT hRows hPairs hCap i

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalFailureBundle
open HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option Elab.async false

structure PairMinimumGradientContext (p K κ : ℝ) (P : PairSignMatrix) : Prop where
  pairNonzero : ∀ i, P i ≠ 0
  rowNonzero : ∀ i, pairOrbitRow P i ≠ 0
  totalNonzero : pairOrbitTotal P ≠ 0
  stationary : ∀ i j, pairMinimumGradient p (pairOrbitRow P i) j =
    κ/(2*K-1)*(∑ r : Fin 3, if r=i then 0 else pairMinimumGradient p (P r) j) -
      1/(2*K-1)*pairMinimumGradient p (pairOrbitTotal P) j

theorem pairMinimumGradientContext_of_chart {p K κ k A d : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hp : 1<p) (hk : 1<k) (hK : 1<K) (hA : A<3)
    (chart : OrderedChart p k A d (pairOrbitRow P) orders signs)
    (failure : tripleDeficit p K (pairOrbitRow P)<0)
    (cost : pairOrbitCost p (2*K-1) P=κ*pairOrbitMass p P)
    (minimum : ∀ Q, κ*pairOrbitMass p Q≤pairOrbitCost p (2*K-1) Q) :
    PairMinimumGradientContext p K κ P := by
  have hp₀ := zero_lt_one.trans hp
  have pairNonzero (i : Fin 3) : P i≠0 := by
    have positive := raw_pair_positive hp.le hk hA (pairOrbitRow P) chart.raw i
    rw [pairOrbit_pair_eq] at positive
    intro zero
    rw [zero,lpNorm_zero hp₀] at positive
    exact (lt_irrefl 0) positive
  have totalNonzero : pairOrbitTotal P≠0 := by
    have positive := chart.raw.total_one
    rw [pairOrbit_total_eq] at positive
    intro zero
    rw [zero,lpNorm_zero hp₀] at positive
    norm_num at positive
  obtain ⟨n0,n1,n2⟩ := Failure.failure_ne_zero hp.le hK.le
    (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) failure
  have rowNonzero (i : Fin 3) : pairOrbitRow P i≠0 := by
    fin_cases i
    · exact n0
    · exact n1
    · exact n2
  exact ⟨pairNonzero, rowNonzero, totalNonzero,
    pairOrbitStationary_coordinate_at_minimum hp hK cost minimum totalNonzero rowNonzero pairNonzero⟩

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem stationaryRowFloorInputs_of_chart {p K κ k A d q : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (hp : 1 < p) (hk : 1 < k) (hkK : k ≤ K) (hA : A ≤ 3 * q) (hq : q < 1)
    (state : GlobalPairFailure p K κ P)
    (chart : OrderedChart p k A d (pairOrbitRow P) orders signs) :
    lpNorm p (pairOrbitTotal P) ≤ q * (∑ i, lpNorm p (pairOrbitRow P i)) ∧
      PairMinimumGradientContext p K κ P := by
  refine ⟨?_, pairMinimumGradientContext_of_chart hp hk (hk.trans_le hkK)
    (by linarith only [hA, hq]) chart state.negative state.cost state.minimum⟩
  rw [← pairOrbit_total_eq, chart.raw.sum]
  linarith only [chart.raw.total_cap, hA]

theorem stationaryRowFloor300_inputs {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (ha : 3 ≤ p) (hb : p ≤ 31/10)
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p (lower300K p) (3 * lower300Q p) (693361/1000000)
      (pairOrbitRow P) orders signs) :
    (27331/25000 : ℝ) ≤ cyclicConstant p ∧
    lpNorm p (pairOrbitTotal P) ≤ (841767/1000000 : ℝ) * (∑ i, lpNorm p (pairOrbitRow P i)) ∧
      PairMinimumGradientContext p (cyclicConstant p) κ P := by
  have inv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) ha
  have hk : (27331/25000 : ℝ) ≤ lower300K p := by
    unfold lower300K
    linarith only [inv]
  have cap : lower300Q p ≤ (841767/1000000 : ℝ) := by
    unfold lower300Q
    linarith only [inv]
  have bounds := Hlawka290.frame_300_bounds p ha hb
  exact ⟨hk.trans bounds.2.1.le, stationaryRowFloorInputs_of_chart
    (by linarith only [ha]) bounds.1 bounds.2.1.le (by linarith only [cap])
    (by norm_num : (841767/1000000 : ℝ) < 1) state chart⟩

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem stationaryRowFloor300_of_chart {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (ha : 3 ≤ p) (hb : p ≤ (31/10 : ℝ))
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p (lower300K p) (3 * lower300Q p) (693361/1000000)
      (pairOrbitRow P) orders signs) (i : Fin 3) :
    (63/1000) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i) := by
  obtain ⟨hK, cap, context⟩ := stationaryRowFloor300_inputs ha hb state chart
  rw [pairOrbit_pair_eq]
  exact pairOrbit_stationary_row_floor300 (by linarith only [ha])
    hb hK state context.totalNonzero context.rowNonzero context.pairNonzero cap i

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution {p κ : ℝ} {P : PairSignMatrix}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (ha : 3 ≤ p) (hb : p ≤ (31/10 : ℝ))
    (state : GlobalPairFailure p (cyclicConstant p) κ P)
    (chart : OrderedChart p (lower300K p) (3 * lower300Q p) (693361/1000000)
      (pairOrbitRow P) orders signs) (i : Fin 3) :
    (63/1000 : ℝ) * lpNorm p (pair (pairOrbitRow P) i) ≤ lpNorm p (pairOrbitRow P i) :=
  stationaryRowFloor300_of_chart ha hb state chart i

#print axioms solution
