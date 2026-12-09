-- Prove2me | solution 1 for Noba2021.Bridges.bvUncompensatedMarginalChar
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:25:30.672485+00:00
-- url     : https://prove2.me/submissions/70097b01-633a-408e-9bc3-929afbd3a315

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_5c.hex_4d.Thm_Noba2021_Bridges_actualTripletAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hBV : BV M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    Integrable (fun z : ℝ => |z|) M.ν ∧
    ∀ t : ℝ≥0, ∀ ξ : ℝ, charFun (P.map (M.X t)) ξ = Complex.exp
      (((t:ℝ):ℂ)*(Complex.I*((b*ξ:ℝ):ℂ)+(∫ z, Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂M.ν))) := by
  dsimp only
  let S := {z : ℝ | |z|<1}
  let c := S.indicator (fun z : ℝ => z)
  have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hS : IntegrableOn (fun z : ℝ => |z|) S M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr hBV.2⟩
  have hL : Integrable (fun z => |z|) M.ν := by
    have H : Sᶜ = {z : ℝ | 1≤|z|} := by ext z; simp [S,not_lt]
    rw [← H] at hBig
    simpa only [union_compl_self,integrableOn_univ] using hS.union hBig
  have hI : IntegrableOn (fun z : ℝ => z) S M.ν := hS.mono'
    measurable_id.aestronglyMeasurable (Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs]))
  have hc : Integrable c M.ν := (integrable_indicator_iff hSm).mpr hI
  refine ⟨hL,fun t ξ => ?_⟩
  obtain ⟨_,hψ⟩ := Noba2021.Bridges.actualTripletAdapter M
  rw [hψ]
  unfold Kyprianou.Ch01.levyTripleExponent
  rw [hBV.1]
  simp only [NNReal.coe_zero,zero_mul,zero_div,Complex.ofReal_zero,sub_zero]
  let g (z : ℝ) : ℂ := Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1
  have hg : Integrable g M.ν := (hL.const_mul |ξ|).mono' (by unfold g; fun_prop)
    (Eventually.of_forall (fun z => by
      have H := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=ξ*z)
      simpa only [g,Real.norm_eq_abs,abs_mul] using H))
  let k : ℂ := Complex.I*(ξ:ℂ)
  have hi : Integrable (fun z => k*((c z:ℝ):ℂ)) M.ν := (hc.ofReal : Integrable (fun z => (c z:ℂ)) M.ν).const_mul _
  have he (z : ℝ) : levyCompensatedIntegrand ξ z=g z-k*((c z:ℝ):ℂ) := by
    have hev : (z:ℂ)*(ξ:ℂ)*Complex.I = Complex.I*((ξ*z:ℝ):ℂ) := by push_cast; ring
    have hv : Complex.I*((ξ*z:ℝ):ℂ)=k*(z:ℂ) := by unfold k; push_cast; ring
    unfold levyCompensatedIntegrand c g S
    by_cases hz : |z|<1 <;> simp [hz,hev,k,mul_assoc]
  simp_rw [he]
  rw [integral_sub hg hi,integral_const_mul,integral_complex_ofReal,show (∫ z, c z ∂M.ν)=∫ z in S,z ∂M.ν from integral_indicator hSm]
  congr 2
  unfold k g
  push_cast
  ring
