-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd.theta_integral_functional_equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:58:41.597568+00:00
-- url     : https://prove2.me/submissions/1c2de415-8b0b-4c8b-bb3a-66c675a5d5d4

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_40.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCIntegrandMulDiagonalToNormOne
import Theorems.hex_3f.hex_a2.Thm_GlobalTheory_CompanionTheory_AdelicThetaSeries_Hd_thetaCIntegrand_mul_diagonalToNormOne
import Theorems.hex_79.hex_6d.Thm_GlobalTheory_CompanionTheory_AdelicThetaSeries_Hd_thetaCIntegrand_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicThetaSeries GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd
theorem _root_.solution (w : InfinitePlace k) {F : (ι → 𝔸[k]) → ℂ}
    (hF : F ∈ schwartzBruhatPi k ι) (ω : HeckeCharacter k) (t : {r : ℝ // 0 < r}) :
    thetaCInt w F ω t⁻¹ =
      ((t : ℝ) : ℂ) ^ Fintype.card ι * thetaCInt w (adelicFourierPi k F) ω⁻¹ t := by
  have hD := isFundamentalDomain_normOneFundamentalDomain k (normOneMeasure k)
  have hDinv : IsFundamentalDomain (↥(diagonalNormOne k).op)
      ((fun x => x⁻¹) ⁻¹' normOneFundamentalDomain k) (normOneMeasure k) := by
    refine hD.preimage_of_equiv
      (Measure.measurePreserving_inv (normOneMeasure k)).quasiMeasurePreserving
      inv_involutive.bijective (fun g x => ?_)
    show (g⁻¹ • x)⁻¹ = g • x⁻¹
    rw [Subgroup.smul_def, Subgroup.smul_def, MulOpposite.smul_eq_mul_unop,
      MulOpposite.smul_eq_mul_unop, Subgroup.coe_inv, MulOpposite.unop_inv, _root_.mul_inv_rev,
      inv_inv]
    exact mul_comm _ _
  have hinvar : ∀ (g : ↥(diagonalNormOne k).op) (x : normOneSubgroup k),
      thetaCIntegrand w (adelicFourierPi k F) ω⁻¹ t (g • x) =
        thetaCIntegrand w (adelicFourierPi k F) ω⁻¹ t x := by
    intro g x
    have hm : MulOpposite.unop (g : (normOneSubgroup k)ᵐᵒᵖ) ∈ diagonalNormOne k := g.2
    obtain ⟨ξ, hξ⟩ := MonoidHom.mem_range.mp (Subgroup.mem_subgroupOf.mp hm)
    have hg : MulOpposite.unop (g : (normOneSubgroup k)ᵐᵒᵖ) = diagonalToNormOne k ξ :=
      Subtype.ext hξ.symm
    rw [Subgroup.smul_def, MulOpposite.smul_eq_mul_unop, hg, thetaCIntegrand_mul_diagonalToNormOne]
  have hms := measurableSet_normOneFundamentalDomain (K := k)
  have step1 : thetaCInt w F ω t⁻¹ = ((t : ℝ) : ℂ) ^ Fintype.card ι *
      ∫ u in normOneFundamentalDomain k,
        thetaCIntegrand w (adelicFourierPi k F) ω⁻¹ t u⁻¹ ∂normOneMeasure k := by
    show ∫ u in normOneFundamentalDomain k, thetaCIntegrand w F ω t⁻¹ u ∂normOneMeasure k = _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hms (fun u _ => ?_)
    exact thetaCIntegrand_inv w hF ω t u
  have step2 : ∫ u in normOneFundamentalDomain k,
        thetaCIntegrand w (adelicFourierPi k F) ω⁻¹ t u⁻¹ ∂normOneMeasure k =
      ∫ u in (fun x => x⁻¹) ⁻¹' normOneFundamentalDomain k,
        thetaCIntegrand w (adelicFourierPi k F) ω⁻¹ t u ∂normOneMeasure k := by
    rw [← integral_indicator hms, ← integral_indicator (hms.preimage measurable_inv),
      ← integral_inv_eq_self (fun u => ((fun x => x⁻¹) ⁻¹' normOneFundamentalDomain k).indicator
        (thetaCIntegrand w (adelicFourierPi k F) ω⁻¹ t) u) (normOneMeasure k)]
    congr 1
  rw [step1, step2, hDinv.setIntegral_eq hD hinvar]
  rfl
end GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd
