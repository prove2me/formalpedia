-- Prove2me | Theorems.hex_17.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_weylEqDualNabla_holds
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.weylEqDualNabla_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:24.742192+00:00
-- url     : https://prove2.me/theorems/17f59315-f04f-5598-8d16-2412acccdada
-- title:
--   Trace Integrality: weyl Eq Dual Nabla holds
-- statement:
--   The Trace Integrality construction uses the weyl Eq Dual Nabla holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PNabla.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PNabla.lean#L10-L10

import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_0d.hex_6e.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_WeTransposeWordTransposeWord
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.weylEqDualNabla_holds : Formalism.GradedWeylDivisibility.WeylEqDualNabla := by sorry
