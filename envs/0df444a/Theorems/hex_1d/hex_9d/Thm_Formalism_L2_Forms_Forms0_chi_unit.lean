-- Prove2me | Theorems.hex_1d.hex_9d.Thm_Formalism_L2_Forms_Forms0_chi_unit
-- name    : Formalism.L2.Forms.Forms0.chi_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:32:07.735427+00:00
-- url     : https://prove2.me/theorems/1d9d13b2-e2da-5391-b8e2-8a75bae08552
-- title:
--   Forms0: chi unit
-- statement:
--   The Forms0 construction uses the chi unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/CharacterFiniteLevelZeroOfForms.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/CharacterFiniteLevelZeroOfForms.lean#L25-L28

import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Theorems.hex_8e.hex_d3.Thm_Formalism_L2_Forms_FormsTied_chi_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions

theorem Formalism.L2.Forms.Forms0.chi_unit {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (i : ℕ) (hi : i ≤ D.R.m) (h : i = 0)
    (x : (T.cls i hi h).lev.U) : ‖((T.cls i hi h).lev.chi x : ℂ)‖ = 1 := by sorry
