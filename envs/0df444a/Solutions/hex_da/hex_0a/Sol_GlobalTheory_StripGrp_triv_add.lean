-- Prove2me | solution 1 for GlobalTheory.StripGrp.triv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:36.331626+00:00
-- url     : https://prove2.me/submissions/6571acbe-be29-4303-8049-42a77a278406

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_3d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactModStabilizer
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotone
import Theorems.hex_59.hex_c5.Thm_GlobalTheory_StripGrp_triv_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
noncomputable section
open GlobalTheory GlobalTheory.StripGrp
variable {k : Type} [Field k] [ValuativeRel k]
namespace GlobalTheory.StripGrp
theorem _root_.solution {χ : kˣ →* ℂˣ} {x y : k} (hx : Triv χ x) (hy : Triv χ y) : Triv χ (x + y) := by
  rcases le_total (valuation k x) (valuation k y) with h | h
  · exact triv_mono ((Valuation.map_add _ _ _).trans (max_le h le_rfl)) hy
  · exact triv_mono ((Valuation.map_add _ _ _).trans (max_le le_rfl h)) hx
end GlobalTheory.StripGrp
