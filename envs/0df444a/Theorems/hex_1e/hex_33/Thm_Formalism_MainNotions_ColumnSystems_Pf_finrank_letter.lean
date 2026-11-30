-- Prove2me | Theorems.hex_1e.hex_33.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_letter
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finrank_letter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:05.960768+00:00
-- url     : https://prove2.me/theorems/1e33f70b-834e-5554-885e-41dc62fbbae7
-- title:
--   Pf: finrank letter
-- statement:
--   The Pf construction uses the finrank letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L104-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L104-L137

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.finrank_letter {D : Formalism.BasicNotions.D7} (h3 : adm3 D) (K : Type) [Field K] [CharZero K] (m d : ℕ) (hm : 1 ≤ m)
    (vec : Bool) :
    Module.finrank K (Formalism.GradedWeylDivisibility.dualWeyl K (m + 1) (m + 1) (nuOf (letterWt m d vec))) = sd m d := by sorry
