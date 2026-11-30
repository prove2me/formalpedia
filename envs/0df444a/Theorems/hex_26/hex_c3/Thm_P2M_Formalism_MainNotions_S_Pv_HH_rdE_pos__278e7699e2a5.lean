-- Prove2me | Theorems.hex_26.hex_c3.Thm_P2M_Formalism_MainNotions_S_Pv_HH_rdE_pos__278e7699e2a5
-- name    : P2M_Formalism_MainNotions_S_Pv_HH_rdE_pos__278e7699e2a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:05.101329+00:00
-- url     : https://prove2.me/theorems/26c3ddd9-5ade-59e4-831c-9e197a11db55
-- title:
--   P2 M Formalism Main Notions S Pv HH rd E pos  278e7699e2a5: P2 M Formalism Main Notions S Pv HH rd E pos  278e7699e2a5
-- statement:
--   The P2 M Formalism Main Notions S Pv HH rd E pos  278e7699e2a5 construction uses the P2 M Formalism Main Notions S Pv HH rd E pos  278e7699e2a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/LeadingMinorEmbeddingBound.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/LeadingMinorEmbeddingBound.lean#L20-L20

import Definitions.hex_a3.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fc.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadingMinorEmbeddingBound
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_S_Pv_HH_rdE_pos__278e7699e2a5 : 0 < D.host.rdE := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«HH».«rdE_pos'» := P2M_Formalism_MainNotions_S_Pv_HH_rdE_pos__278e7699e2a5
