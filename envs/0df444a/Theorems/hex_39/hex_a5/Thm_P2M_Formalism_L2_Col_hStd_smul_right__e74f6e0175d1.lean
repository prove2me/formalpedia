-- Prove2me | Theorems.hex_39.hex_a5.Thm_P2M_Formalism_L2_Col_hStd_smul_right__e74f6e0175d1
-- name    : P2M_Formalism_L2_Col_hStd_smul_right__e74f6e0175d1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:14:31.849418+00:00
-- url     : https://prove2.me/theorems/39a50ac5-543e-5f44-a8cd-bbee634252f6
-- title:
--   P2 M Formalism L2 Col h Std smul right  e74f6e0175d1: P2 M Formalism L2 Col h Std smul right  e74f6e0175d1
-- statement:
--   The P2 M Formalism L2 Col h Std smul right  e74f6e0175d1 construction uses the P2 M Formalism L2 Col h Std smul right  e74f6e0175d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedU.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedU.lean#L64-L65

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem P2M_Formalism_L2_Col_hStd_smul_right__e74f6e0175d1 (r : 𝓞 E) (x y : Sp E n) : hStd E n x (r • y) = r • hStd E n x y := by sorry

alias «Formalism».«L2».«Col».«hStd_smul_right'» := P2M_Formalism_L2_Col_hStd_smul_right__e74f6e0175d1
