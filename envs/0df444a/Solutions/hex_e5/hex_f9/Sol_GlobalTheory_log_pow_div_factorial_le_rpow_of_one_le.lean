-- Prove2me | solution 1 for GlobalTheory.log_pow_div_factorial_le_rpow_of_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:30.748823+00:00
-- url     : https://prove2.me/submissions/1a58404a-2d45-4cdc-a1d3-df52da3eb75e

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_88.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegulatorLeSumSmallIdealsInClassStatement
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBoundStatement
import Definitions.hex_00.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberMulRegulatorLeSqrtDiscrRpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {u s : ℝ} (hu : 1 ≤ u) (hs : 1 ≤ s) (r : ℕ) :
    Real.log u ^ r / (r.factorial : ℝ) ≤ u ^ s := by
  have h := Real.pow_div_factorial_le_exp (Real.log u) (Real.log_nonneg hu) r
  rw [Real.exp_log (by linarith)] at h
  refine h.trans ?_
  calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
    _ ≤ u ^ s := Real.rpow_le_rpow_of_exponent_le hu hs
end GlobalTheory
