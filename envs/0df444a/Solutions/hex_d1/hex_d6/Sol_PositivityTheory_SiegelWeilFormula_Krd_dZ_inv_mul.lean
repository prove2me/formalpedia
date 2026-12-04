-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.dZ_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:43:10.87678+00:00
-- url     : https://prove2.me/submissions/163fbc72-6a22-492c-a8f6-e2e08d9a1b89

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
import Theorems.hex_2f.hex_6f.Thm_PositivityTheory_SiegelWeilFormula_Krd_dZ_mul
import Theorems.hex_4f.hex_00.Thm_PositivityTheory_SiegelWeilFormula_Krd_dZ_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd
variable {n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.Krd
theorem _root_.solution {ζ : ℂ} (h : ζ ≠ 0) : dZ n ζ⁻¹ * dZ n ζ = 1 := by
  rw [dZ_mul, inv_mul_cancel₀ h, dZ_one]
end PositivityTheory.SiegelWeilFormula.Krd
