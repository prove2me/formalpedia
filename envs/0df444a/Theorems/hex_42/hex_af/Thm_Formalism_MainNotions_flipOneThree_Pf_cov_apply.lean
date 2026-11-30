-- Prove2me | Theorems.hex_42.hex_af.Thm_Formalism_MainNotions_flipOneThree_Pf_cov_apply
-- name    : Formalism.MainNotions.flipOneThree.Pf.cov_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:33.138141+00:00
-- url     : https://prove2.me/theorems/42af2af9-2560-53da-94ee-624b489340f2
-- title:
--   Pf: cov apply
-- statement:
--   The Pf construction uses the cov apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankLetter.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankLetter.lean#L25-L43

import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.cov_apply (m : ℕ) (d : ℤ) (i : Fin (m + 2)) :
    (Fin.cons d (Fin.snoc (fun _ : Fin m => d) 0) : Fin (m + 2) → ℤ) i =
      if i = Fin.last (m + 1) then 0 else d := by sorry
