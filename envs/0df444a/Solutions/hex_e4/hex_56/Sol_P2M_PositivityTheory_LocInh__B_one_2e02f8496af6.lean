-- Prove2me | solution 1 for P2M_PositivityTheory_LocInh__B_one_2e02f8496af6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:42:31.250789+00:00
-- url     : https://prove2.me/submissions/7bc65b10-056d-4d54-b03e-9e1d6999233c

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Theorems.hex_94.hex_2e.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__CD__B_aux_1c6ad6462754
import Theorems.hex_4a.hex_e5.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_one_aux_c1a7c84ea86f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open GaloisCommutant
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution (b : Per6.Bcris l) : Per6.σB (1 : GQ l) b = b :=
  ιCD_injective ((ιCD_σB_aux 1 b).trans (σD_one_aux _))
end PositivityTheory.LocInh
