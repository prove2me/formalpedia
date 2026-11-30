-- Prove2me | Theorems.hex_48.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_hermitian_form_H1_eq
-- name    : Formalism.L2.GlobalTheoryTheory.hermitian_form_H1_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:41.288131+00:00
-- url     : https://prove2.me/theorems/489a8dd2-13d3-5304-9e8e-6f235b09eb34
-- title:
--   Global Theory Theory: hermitian form H1 eq
-- statement:
--   The Global Theory Theory construction uses the hermitian form H1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L10-L10

import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions NumberField

theorem Formalism.L2.GlobalTheoryTheory.hermitian_form_H1_eq (Λ : AddSubgroup ℂ) (z w : ℂ) : GL3Theta.hf1 Λ z w = H1 Λ z w := by sorry
