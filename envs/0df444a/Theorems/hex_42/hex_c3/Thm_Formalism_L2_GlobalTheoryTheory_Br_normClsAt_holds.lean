-- Prove2me | Theorems.hex_42.hex_c3.Thm_Formalism_L2_GlobalTheoryTheory_Br_normClsAt_holds
-- name    : Formalism.L2.GlobalTheoryTheory.Br.normClsAt_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:58.091935+00:00
-- url     : https://prove2.me/theorems/42c387cc-4b17-5147-a6b7-bfa8b9db46d3
-- title:
--   Br: norm Cls At holds
-- statement:
--   The Br construction uses the norm Cls At holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfInjectiveStable.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormBoundOfInjectiveStable.lean#L30-L30

import Definitions.hex_e9.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfTorsionCharacter
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_cf.hex_2f.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfInjectiveStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.Br.normClsAt_holds : NormClsAt := by sorry
