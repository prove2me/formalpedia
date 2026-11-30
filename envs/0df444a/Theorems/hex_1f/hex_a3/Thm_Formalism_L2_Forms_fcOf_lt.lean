-- Prove2me | Theorems.hex_1f.hex_a3.Thm_Formalism_L2_Forms_fcOf_lt
-- name    : Formalism.L2.Forms.fcOf_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:58:03.250061+00:00
-- url     : https://prove2.me/theorems/1fa38344-c68a-428b-82c8-9fbcc4b33396
-- title:
--   Forms: fc Of lt
-- statement:
--   The Forms construction uses the fc Of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FormsTied.lean#L82-L82

import Definitions.hex_d1.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_LastCoordinateUniformizerVectorSpansOrthogonalLi
import Definitions.hex_f3.hex_ee.Def_Formalism_LocalToGlobal_HermitianForms_TransportT
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7}

theorem Formalism.L2.Forms.fcOf_lt {R : Ranks} {i : ℕ} (h : i + 1 < R.m) : fcOf R i = R.N i := by sorry
