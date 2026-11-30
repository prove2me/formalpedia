-- Prove2me | Theorems.hex_3b.hex_05.Thm_Formalism_RepresentationBoundsCohomology_JN_ceiling_bound_holds
-- name    : Formalism.RepresentationBoundsCohomology.JN.ceiling_bound_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:07:42.609867+00:00
-- url     : https://prove2.me/theorems/3b050726-1f6d-516a-8880-59cd0f99cdc8
-- title:
--   JN: ceiling bound holds
-- statement:
--   The JN construction uses the ceiling bound holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/RegulatorQuotientCaseA.lean#L125-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/RegulatorQuotientCaseA.lean#L125-L145

import Definitions.hex_43.hex_9b.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_StatementA
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JN.ceiling_bound_holds : StatCeil := by sorry
