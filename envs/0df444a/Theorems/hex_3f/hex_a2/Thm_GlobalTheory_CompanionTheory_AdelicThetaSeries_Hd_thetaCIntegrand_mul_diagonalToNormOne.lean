-- Prove2me | Theorems.hex_3f.hex_a2.Thm_GlobalTheory_CompanionTheory_AdelicThetaSeries_Hd_thetaCIntegrand_mul_diagonalToNormOne
-- name    : GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd.thetaCIntegrand_mul_diagonalToNormOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:18:11.21412+00:00
-- url     : https://prove2.me/theorems/3fa29102-0b82-5a6b-9c1a-88901be756ac
-- title:
--   Hd: theta CIntegrand mul diagonal To Norm One
-- statement:
--   The Hd construction uses the theta CIntegrand mul diagonal To Norm One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ThetaCIntegrandMulDiagonalToNormOne.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ThetaCIntegrandMulDiagonalToNormOne.lean#L29-L38

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_40.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCIntegrandMulDiagonalToNormOne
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

theorem GlobalTheory.CompanionTheory.AdelicThetaSeries.Hd.thetaCIntegrand_mul_diagonalToNormOne (w : InfinitePlace k) (F : (ι → 𝔸[k]) → ℂ)
    (ω : HeckeCharacter k) (t : {r : ℝ // 0 < r}) (ξ : kˣ) (u : normOneSubgroup k) :
    thetaCIntegrand w F ω t (u * diagonalToNormOne k ξ) = thetaCIntegrand w F ω t u := by sorry
