-- Prove2me | Theorems.hex_48.hex_59.Thm_Formalism_MainNotions_LemmaBAlt_colH_const_of_notMem
-- name    : Formalism.MainNotions.LemmaBAlt.colH_const_of_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:23:03.042918+00:00
-- url     : https://prove2.me/theorems/4859dfc0-ac0c-5455-a62c-b207646776ee
-- title:
--   Lemma BAlt: col H const of not Mem
-- statement:
--   The Lemma BAlt construction uses the col H const of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L83-L106

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.colH_const_of_notMem {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (hc : c ∉ colRange mu)
    (i j : Fin (N + 1)) : colH (mu i) c = colH (mu j) c := by sorry
