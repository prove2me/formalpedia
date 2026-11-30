-- Prove2me | Theorems.hex_34.hex_1c.Thm_Formalism_MainNotions_J_isUnitri_iff
-- name    : Formalism.MainNotions.J.isUnitri_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:31.888492+00:00
-- url     : https://prove2.me/theorems/341c48a2-33a2-5221-bc6e-aabdd52741e5
-- title:
--   J: is Unitri iff
-- statement:
--   The J construction uses the is Unitri iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLp.lean#L101-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLp.lean#L101-L112

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_fc.hex_86.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Finset Matrix

theorem Formalism.MainNotions.J.isUnitri_iff {n : ℕ} {F : Type} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    StandardLattice.IsUnitri A ↔ Pat (upS n) A := by sorry
