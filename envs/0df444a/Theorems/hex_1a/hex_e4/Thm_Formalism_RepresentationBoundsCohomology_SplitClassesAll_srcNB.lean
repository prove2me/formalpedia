-- Prove2me | Theorems.hex_1a.hex_e4.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_srcNB
-- name    : Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:08:18.957419+00:00
-- url     : https://prove2.me/theorems/1ae4aa4e-ff48-5ddd-97ab-8cbfa894632c
-- title:
--   Split Classes All: src NB
-- statement:
--   The Split Classes All construction uses the src NB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/SrcNO.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitClassesAll/SplitClassesProofs/SrcNO.lean#L10-L29

import Definitions.hex_5b.hex_f7.Def_Formalism_WachLatticeTwists_SplitClassesAll_StatSrcNB
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_7c.hex_69.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SrcNO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JN

theorem Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNB : StatSrcNB := by sorry
