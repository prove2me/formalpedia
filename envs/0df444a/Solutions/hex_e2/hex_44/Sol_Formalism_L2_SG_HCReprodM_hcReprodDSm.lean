-- Prove2me | solution 1 for Formalism.L2.SG.HCReprodM.hcReprodDSm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:55.137661+00:00
-- url     : https://prove2.me/submissions/09321ba7-ad94-4a64-8481-06251e0943f1

import Mathlib
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Theorems.hex_db.hex_ff.Thm_Formalism_L2_SG_HCReprodM_hcReprodDSc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.BridgeCPX
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HCReprodM
namespace Formalism.L2.SG.HCReprodM
theorem _root_.solution : HCReprodDSm := by
  intro n ε lam H _ _ _ σ hds w hw
  obtain ⟨α, hc, hcs, hi, he⟩ := hcReprodDSc n ε lam H σ hds w hw
  obtain ⟨a, ha⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨α, tsupport α, a, hcs.isCompact, hc.measurable, fun g hg => subset_tsupport α hg, ha, hi, he⟩
end Formalism.L2.SG.HCReprodM
