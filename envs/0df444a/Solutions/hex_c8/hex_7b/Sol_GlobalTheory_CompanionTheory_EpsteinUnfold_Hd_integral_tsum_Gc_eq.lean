-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.integral_tsum_Gc_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:56:38.423241+00:00
-- url     : https://prove2.me/submissions/ff89eb2d-1af6-42ec-a315-3a84287d2160

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_85.hex_ea.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_inner_eq
import Theorems.hex_1c.hex_f6.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_integrable_tsum_Gc
import Theorems.hex_52.hex_04.Thm_GroundTheory_Global_integral_ideleMeasure_eq_integral_fundamentalDomain
import Theorems.hex_7b.hex_e9.Thm_GroundTheory_Global_integral_posRealMeasure
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (w : InfinitePlace k) {F : (ι → 𝔸[k]) → ℂ}
    (hF : F ∈ schwartzBruhatPi k ι) (ω : HeckeCharacter k) {z : ℂ}
    (hz : (Fintype.card ι : ℝ) < z.re) (hz1 : 1 < z.re) :
    ∫ x, ∑' l : Projectivization k (ι → k), Gc F ω z l x ∂ideleMeasure k =
      mellin (fun x ↦ thetaCFun w F ω x - thetaCConst F ω)
        (z + (archExponent w ω : ℂ) * Complex.I) := by
  set y := z + (archExponent w ω : ℂ) * Complex.I with hy
  set g : ℝ → ℂ := fun x ↦ (thetaCFun w F ω x - thetaCConst F ω) * (x : ℂ) ^ y with hg
  rw [integral_ideleMeasure_eq_integral_fundamentalDomain w (integrable_tsum_Gc w hF ω hz hz1)]
  have h : (fun t : {r : ℝ // 0 < r} ↦ ∫ u in normOneFundamentalDomain k, ∑' ξ : kˣ,
        ∑' l : Projectivization k (ι → k),
        Gc F ω z l (diagonal k ξ * moduleSection w t * (u : IdeleGroup k)) ∂normOneMeasure k) =
      fun t : {r : ℝ // 0 < r} ↦ g (t : ℝ) := by
    funext t
    exact inner_eq w hF ω z t
  rw [h, integral_posRealMeasure g, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hx)
  simp only [hg, Complex.real_smul, smul_eq_mul]
  rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one, Complex.ofReal_inv, div_eq_mul_inv]
  ring
