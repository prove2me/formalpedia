-- Prove2me | Theorems.hex_3b.hex_1f.Thm_Formalism_MainNotions_BridgeHW_lWeylU_of
-- name    : Formalism.MainNotions.BridgeHW.lWeylU_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:48:49.34106+00:00
-- url     : https://prove2.me/theorems/3b1fb3b4-5056-5a8b-b731-b7fbd3b39559
-- title:
--   Bridge HW: l Weyl U of
-- statement:
--   The Bridge HW construction uses the l Weyl U of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeHW.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeHW.lean#L20-L21

import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_64.hex_2f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeHW
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeHW
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
variable {eps : ℝ} (Fm : FamP eps)
variable [Fact Formalism.MainNotions.DiscreteSeriesWeylDimension.HighestWeightExists]

theorem Formalism.MainNotions.BridgeHW.lWeylU_of (weylLawBound : LocalBesselAndTopKernel.FirstSizeStatement) : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0 := by sorry
