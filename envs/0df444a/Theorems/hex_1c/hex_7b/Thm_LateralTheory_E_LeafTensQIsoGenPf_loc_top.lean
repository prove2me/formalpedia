-- Prove2me | Theorems.hex_1c.hex_7b.Thm_LateralTheory_E_LeafTensQIsoGenPf_loc_top
-- name    : LateralTheory.E.LeafTensQIsoGenPf.loc_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:37:46.930525+00:00
-- url     : https://prove2.me/theorems/1c7bc407-27af-56a7-a233-e1682bc39725
-- title:
--   Leaf Tens QIso Gen Pf: loc top
-- statement:
--   The Leaf Tens QIso Gen Pf construction uses the loc top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoGenPf.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTensQIsoGenPf.lean#L9-L10

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_78.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleComplexAcyclicIffLocalExactness
import Definitions.hex_45.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoGenPf
import Theorems.hex_19.hex_7e.Thm_LateralTheory_EtaleFoundations_columnPf_loc_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensQIsoGenPf

theorem LateralTheory.E.LeafTensQIsoGenPf.loc_top (U : Scheme.{0}) (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop) (h : ∀ V g, P V g) : Loc U P := by sorry
