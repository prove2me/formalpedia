-- Prove2me | solution 1 for GlobalTheory.T.coeff_mem_of_coeff_cob1_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:17:17.548452+00:00
-- url     : https://prove2.me/submissions/3a2bcc3c-56d8-4e8b-931a-0c440392e7e2

import Mathlib
import Definitions.hex_6c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemA
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_91.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemAStatement
import Theorems.hex_21.hex_53.Thm_GlobalTheory_QLog_coeff_mem_ideal_of_formalGroupCoboundaryOne_coeff_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ I : Ideal O, (p : O) ∈ I → ∀ s : MvPowerSeries (Fin d) O, (∀ α, coeff α (cob1 c.μ s) ∈ I) → ∀ α, coeff α s ∈ I := by
  first | exact @GlobalTheory.QLog.coeff_mem_ideal_of_formalGroupCoboundaryOne_coeff_mem | exact GlobalTheory.QLog.coeff_mem_ideal_of_formalGroupCoboundaryOne_coeff_mem | (intros; apply GlobalTheory.QLog.coeff_mem_ideal_of_formalGroupCoboundaryOne_coeff_mem <;> assumption)
end _root_.GlobalTheory.T
