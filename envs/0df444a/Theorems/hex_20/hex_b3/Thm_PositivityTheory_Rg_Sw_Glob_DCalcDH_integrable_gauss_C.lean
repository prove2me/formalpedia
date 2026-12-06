-- Prove2me | Theorems.hex_20.hex_b3.Thm_PositivityTheory_Rg_Sw_Glob_DCalcDH_integrable_gauss_C
-- name    : PositivityTheory.Rg.Sw.Glob.DCalcDH.integrable_gauss_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:08:35.709969+00:00
-- url     : https://prove2.me/theorems/20b3b876-db50-5dc9-8807-7a5ad4e2b13e
-- title:
--   DCalc DH: integrable gauss C
-- statement:
--   The DCalc DH construction uses the integrable gauss C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcD.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcD.lean#L61-L66

import Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
import Definitions.hex_b3.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_PowMulExpLeHalfExp
import Definitions.hex_3c.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcDH
open DCalcH DCalcBH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DCalcDH.integrable_gauss_C (a : ℝ) (ha : 0 < a) : Integrable (fun z : ℂ => Real.exp (-(a * ‖z‖ ^ 2))) := by sorry
