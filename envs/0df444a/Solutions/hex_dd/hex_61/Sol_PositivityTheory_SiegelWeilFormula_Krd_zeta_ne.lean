-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Krd.zeta_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:12:31.41394+00:00
-- url     : https://prove2.me/submissions/16bd654e-ccba-4e4c-b8c0-accbca8fe3f0

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose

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
theorem _root_.solution {ε : ℤˣ} {ζ : ℂ} (hζ : ε = -1 ∧ ζ = 1 ∨ ε = 1 ∧ ζ = Complex.I) : ζ ≠ 0 := by
  rcases hζ with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact one_ne_zero
  · exact Complex.I_ne_zero
end PositivityTheory.SiegelWeilFormula.Krd
