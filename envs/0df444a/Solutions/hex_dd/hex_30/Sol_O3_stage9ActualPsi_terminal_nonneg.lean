-- Prove2me | solution 1 for O3.stage9ActualPsi_terminal_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:31.144355+00:00
-- url     : https://prove2.me/submissions/3c708706-5b53-4c58-96ec-ccd0e65b4516

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Theorems.hex_d4.hex_0d.Thm_O3_ogmgTerminalDescentCheck_source_iff


set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution
    (cfg : OGMGExecutionConfig d) (fstar : ℝ) (hM : 0 < cfg.M)
    (hterminal : (ogmgTerminalDescentCheck cfg).Holds)
    (hlower : fstar ≤ (ogmgTerminalObservation cfg).value) :
    0 ≤ stage9ActualPsi cfg fstar cfg.horizon := by
  have hdescent := (ogmgTerminalDescentCheck_source_iff cfg hM).mp hterminal
  unfold stage9ActualPsi Stage9Certificate.ogmgPsi ogmgFunctionValue
    ogmgGradientSq
  linarith
end O3
