-- Prove2me | Theorems.hex_28.hex_71.Thm_Formalism_G0_TopsWeightFunctionBounds_snocF_last
-- name    : Formalism.G0.TopsWeightFunctionBounds.snocF_last
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:11:54.177452+00:00
-- url     : https://prove2.me/theorems/28710e4b-e177-4a81-b15e-23500e8e72cc
-- title:
--   Tops Weight Function Bounds: snoc F last
-- statement:
--   The Tops Weight Function Bounds construction uses the snoc F last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TopsChoicePartB.lean#L556-L557
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TopsChoicePartB.lean#L556-L557

import Definitions.hex_b2.hex_c6.Def_Formalism_SubspaceCounting_TopsChoiceSecondBound
import Definitions.hex_3a.hex_f6.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
open Formalism Formalism.G0 Formalism.G0.TopsWeightFunctionBounds

theorem Formalism.G0.TopsWeightFunctionBounds.snocF_last {j : ℕ} (u : Fin j → ℕ) (v : ℕ) (l : Fin (j + 1)) (h : ¬ l.val < j) :
    snocF u v l = v := by sorry
