-- Prove2me | solution 1 for Formalism.L2.SG.ProjRows.projRows_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:47:39.303663+00:00
-- url     : https://prove2.me/submissions/d361568f-c8ac-4ebc-b53f-dd043bdb5cf0

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ProjRows
namespace Formalism.L2.SG.ProjRows
theorem _root_.solution (hS : SchurConv) (hC : ConvProj) : ProjRows := by
  intro G _ _ _ _ _ _ μ _ _ _ Hσ _ _ σ d w hU hF hw hL K _ _ π T hπ hT
  exact hC G μ (phOf σ w d) (coefM σ w) hL (hS G μ Hσ σ d w hU hF hw).1 K π T hπ hT
end Formalism.L2.SG.ProjRows
