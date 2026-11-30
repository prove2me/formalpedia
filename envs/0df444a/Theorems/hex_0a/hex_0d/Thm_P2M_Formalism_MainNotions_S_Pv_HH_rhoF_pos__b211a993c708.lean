-- Prove2me | Theorems.hex_0a.hex_0d.Thm_P2M_Formalism_MainNotions_S_Pv_HH_rhoF_pos__b211a993c708
-- name    : P2M_Formalism_MainNotions_S_Pv_HH_rhoF_pos__b211a993c708
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:05.101543+00:00
-- url     : https://prove2.me/theorems/0a0d8b56-6e44-5175-84c3-991b26157d85
-- title:
--   P2 M Formalism Main Notions S Pv HH rho F pos  b211a993c708: P2 M Formalism Main Notions S Pv HH rho F pos  b211a993c708
-- statement:
--   The P2 M Formalism Main Notions S Pv HH rho F pos  b211a993c708 construction uses the P2 M Formalism Main Notions S Pv HH rho F pos  b211a993c708 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/LeadingMinorEmbeddingBound.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/LeadingMinorEmbeddingBound.lean#L47-L48

import Definitions.hex_a3.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fc.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadingMinorEmbeddingBound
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

theorem P2M_Formalism_MainNotions_S_Pv_HH_rhoF_pos__b211a993c708 (a : Fin (D.R.rS + 1)) : 0 < rhoF D a := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«HH».«rhoF_pos'» := P2M_Formalism_MainNotions_S_Pv_HH_rhoF_pos__b211a993c708
