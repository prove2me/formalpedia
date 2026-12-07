-- Prove2me | solution 2 for DiscreteGroups.sglob.LConv.longElt_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:12:10.355401+00:00
-- url     : https://prove2.me/submissions/4ca54e7e-ce54-4ec6-814d-76b0d3f44791

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Filter Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}
theorem solution (n : ℕ) : (longElt n k)⁻¹ = longElt n k := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
