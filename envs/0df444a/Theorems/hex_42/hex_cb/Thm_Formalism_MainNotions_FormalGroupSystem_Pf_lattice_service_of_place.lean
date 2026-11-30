-- Prove2me | Theorems.hex_42.hex_cb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lattice_service_of_place
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.lattice_service_of_place
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:27:41.439603+00:00
-- url     : https://prove2.me/theorems/42cb0f11-046d-51c8-a775-b4b32829a7a2
-- title:
--   Pf: lattice service of place
-- statement:
--   The Pf construction uses the lattice service of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L205-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/StabilizerCount.lean#L205-L210

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.lattice_service_of_place (D : Formalism.BasicNotions.D7) (G : GAtP p) (h0 : 0 < G.P.nV) (hA : Adm6 D G) : Conclusion6 D G := by sorry
