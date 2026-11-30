-- Prove2me | solution 1 for LateralTheory.E.BaseAICPf.BaseAIC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:35:10.550211+00:00
-- url     : https://prove2.me/submissions/7fd7f3dc-f06b-490d-bb93-261fd5240ea9

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_bd.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_AICOpenPf
import Definitions.hex_dd.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure_AicLoc
import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Theorems.hex_28.hex_0f.Thm_LateralTheory_E_BaseAICPf_aic_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial LateralTheory.E.t_E2Cut LateralTheory.E.AICOpenPf
open LateralTheory LateralTheory.E LateralTheory.E.BaseAICPf
namespace LateralTheory.E.BaseAICPf
theorem _root_.solution (h1 : BaseInt) (h2 : BaseLoc) : LateralTheory.E.FibreEqvPf.BaseAIC := by
  intro Z S c _ _ _ hZ hS x
  have : IsIntegral (Limits.pullback c (S.fromSpecStalk x) : Scheme.{0}) := h1 c hZ hS x
  exact ⟨this, fun U _ hne => aic_of_local (h2 c hZ hS x) U hne⟩
end LateralTheory.E.BaseAICPf
