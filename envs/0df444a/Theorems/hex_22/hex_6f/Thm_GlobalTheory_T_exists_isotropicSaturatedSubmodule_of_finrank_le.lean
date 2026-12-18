-- Prove2me | Theorems.hex_22.hex_6f.Thm_GlobalTheory_T_exists_isotropicSaturatedSubmodule_of_finrank_le
-- name    : GlobalTheory.T.exists_isotropicSaturatedSubmodule_of_finrank_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:36:57.609307+00:00
-- url     : https://prove2.me/theorems/226ff049-95a2-5b19-8803-d23f8590e8a6
-- title:
--   T: exists isotropic Saturated Submodule of finrank le
-- statement:
--   The T construction uses the exists isotropic Saturated Submodule of finrank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedSubmoduleOfFinrankLeStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsotropicSaturatedSubmoduleOfFinrankLeStatement.lean#L11-L13

import Mathlib
import Definitions.hex_fe.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedSubmoduleOfFinrankLe
import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_92.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicSaturatedSubmoduleOfFinrankLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isotropicSaturatedSubmodule_of_finrank_le : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) (r : ℕ), r ≤ min D.p D.q →
    ∃ Z : Submodule (𝓞 E) D.La, IsIsoSat D Z ∧ Module.finrank (𝓞 E) Z = r := by sorry
