-- Prove2me | Theorems.hex_28.hex_90.Thm_Formalism_L2_SG_HaarRelevantTerms_rHaarRelC_of
-- name    : Formalism.L2.SG.HaarRelevantTerms.rHaarRelC_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:41.922375+00:00
-- url     : https://prove2.me/theorems/2890af6d-997c-561d-9b8f-f2b1c58ccf1d
-- title:
--   Haar Relevant Terms: r Haar Rel C of
-- statement:
--   The Haar Relevant Terms construction uses the r Haar Rel C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HaarRelevantTerms.lean#L44-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HaarRelevantTerms.lean#L44-L64

import Mathlib
import Definitions.hex_8b.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarPushforward
import Definitions.hex_11.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MapConjOfBounded
import Definitions.hex_a0.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HaarRelevantTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.TermOp.Vanish Formalism.L2.SG.CovariantRepresentation Formalism.L2.SG.HaarPushforward
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.HaarRelevantTerms

theorem Formalism.L2.SG.HaarRelevantTerms.rHaarRelC_of (hN : NLamNinf) (hG : PsiInfChar) (h1 : RClosedC) (h2 : RODiscreteC) (h3 : RCocompactC)
    (hNR : NonRelCharC) (hFD : FixDecC) : RHaarRelC := by sorry
