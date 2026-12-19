-- Prove2me | Theorems.hex_41.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutBP_CompactFormNormalFormDomination_nfTopDomAllJ_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.nfTopDomAllJ_of_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T23:47:31.783486+00:00
-- url     : https://prove2.me/theorems/418dda8e-1c65-50a2-a030-97ef0d7a1f6a
-- title:
--   Compact Form Normal Form Domination: nf Top Dom All J of cut
-- statement:
--   The Compact Form Normal Form Domination construction uses the nf Top Dom All J of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalS.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalS.lean#L19-L49

import Definitions.hex_da.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCopy2
import Definitions.hex_69.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopFinal
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
import Definitions.hex_83.hex_b5.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopFormCpt
import Definitions.hex_f8.hex_2e.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.nfTopDomAllJ_of_cut (hZ : NFDomZero) (hP : NFDomPtwS) (hL : DominatedL2OperatorBound) (hM : NFDomMeas) : NFTopDomAllJ := by sorry
