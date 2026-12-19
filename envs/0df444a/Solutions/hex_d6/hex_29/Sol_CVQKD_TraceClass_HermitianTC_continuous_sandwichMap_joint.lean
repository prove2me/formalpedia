-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.continuous_sandwichMap_joint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:43.645372+00:00
-- url     : https://prove2.me/submissions/d3ac53f1-f1e6-496c-b78d-cf030cbe7fd2

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity

noncomputable section

section
/-! Continuity of operator sandwiches in the actual Hermitian trace norm.
Real polarization and the proved sandwich trace-norm bound produce a bounded
bilinear map; no continuity in the weaker ambient operator norm is substituted. -/

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap NormedSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The sandwich maps themselves vary continuously as bounded maps between
actual trace-class normed spaces. -/
private theorem continuous_sandwichCLM : Continuous (sandwichCLM :
    (H →L[ℂ] G) → (HermitianTC H →L[ℝ] HermitianTC G)) := by
  have h : (sandwichCLM : (H →L[ℂ] G) → (HermitianTC H →L[ℝ] HermitianTC G)) =
      fun A => (1 / 2 : ℝ) • symmetricCrossOperatorCLM A A := by
    funext A
    ext T
    change sandwichMap A T = (1 / 2 : ℝ) • symmetricCross T A A
    rw [symmetricCross_self, smul_smul]
    norm_num
  rw [h]
  exact ((symmetricCrossOperatorCLM (H := H) (G := G)).continuous.clm_apply
    continuous_id).const_smul (1 / 2 : ℝ)
end CVQKD.TraceClass.HermitianTC
end

/-! Continuity of operator sandwiches in the actual Hermitian trace norm.
Real polarization and the proved sandwich trace-norm bound produce a bounded
bilinear map; no continuity in the weaker ambient operator norm is substituted. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap NormedSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution :
    Continuous (fun p : (H →L[ℂ] G) × HermitianTC H => sandwichMap p.1 p.2) :=
  (continuous_sandwichCLM.comp continuous_fst).clm_apply continuous_snd
