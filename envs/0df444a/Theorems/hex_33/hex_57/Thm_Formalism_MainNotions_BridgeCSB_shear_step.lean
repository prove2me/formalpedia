-- Prove2me | Theorems.hex_33.hex_57.Thm_Formalism_MainNotions_BridgeCSB_shear_step
-- name    : Formalism.MainNotions.BridgeCSB.shear_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:53:11.846448+00:00
-- url     : https://prove2.me/theorems/335788a0-981b-507d-b4bd-5430851091bc
-- title:
--   Bridge CSB: shear step
-- statement:
--   The Bridge CSB construction uses the shear step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L276-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L276-L307

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB

theorem Formalism.MainNotions.BridgeCSB.shear_step {ι : Type} [Fintype ι] [DecidableEq ι] (ht : ι → ℕ) (S : (ι → ℝ) → (ι → ℝ)) (hS : Measurable S)
    (hsh : ∀ (i : ι) (x y : ι → ℝ), (∀ j, ht j < ht i → x j = y j) → S x i - x i = S y i - y i) (p : ℕ) :
    MeasurePreserving (fun y : ι → ℝ => fun i => if ht i = p then S y i else y i) volume volume := by sorry
