-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.IT.pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:03.425594+00:00
-- url     : https://prove2.me/submissions/71496fc8-1015-4858-bd8e-e9959c968b8f

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_13.hex_e9.Thm_LateralTheory_E_t_E2Cut_IL_pre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
namespace IT
theorem _root_.solution {X S : Scheme.{0}} {p : X ⟶ S} (h : IT p) {W : Scheme.{0}} (v : W ⟶ X) (hv : IsIntegralHom v) : IT (v ≫ p) := by
  cases h with
  | int p hp => exact IT.int _ inferInstance
  | step c k p hk hc e => exact IT.step (v ≫ c) k _ hk (hc.pre v hv) (by rw [Category.assoc, e])
end IT
end LateralTheory.E.t_E2Cut
