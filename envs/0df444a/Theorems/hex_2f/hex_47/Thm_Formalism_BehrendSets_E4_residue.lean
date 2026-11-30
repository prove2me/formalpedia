-- Prove2me | Theorems.hex_2f.hex_47.Thm_Formalism_BehrendSets_E4_residue
-- name    : Formalism.BehrendSets.E4.residue
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:20:47.652725+00:00
-- url     : https://prove2.me/theorems/2f47e483-5225-4533-bd27-dff055c0a94f
-- title:
--   E4: residue
-- statement:
--   The E4 construction uses the residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BehrendSets/BehrendVariance/MemWindowIff.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BehrendSets/BehrendVariance/MemWindowIff.lean#L16-L29

import Mathlib
import Definitions.hex_3c.hex_9d.Def_Formalism_BehrendSets_StatementE
import Definitions.hex_ad.hex_b8.Def_Formalism_BehrendSets_BehrendVariance_ProbEqSumIte
import Definitions.hex_83.hex_df.Def_Formalism_BehrendSets_BehrendVariance_Select
import Definitions.hex_7c.hex_31.Def_Formalism_BehrendSets_BehrendVariance_MemWindowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.BehrendSets Formalism.BehrendSets.E4
open Formalism.BehrendSets Formalism.BehrendSets.Rand
variable {α : Type} [DecidableEq α]

theorem Formalism.BehrendSets.E4.residue (o j i : ℕ) (hj : j < o) (hd : o ∣ j + i) : (o - i % o) % o = j := by sorry
