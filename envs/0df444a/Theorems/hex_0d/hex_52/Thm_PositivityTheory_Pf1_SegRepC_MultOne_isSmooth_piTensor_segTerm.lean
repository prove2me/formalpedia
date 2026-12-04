-- Prove2me | Theorems.hex_0d.hex_52.Thm_PositivityTheory_Pf1_SegRepC_MultOne_isSmooth_piTensor_segTerm
-- name    : PositivityTheory.Pf1.SegRepC.MultOne.isSmooth_piTensor_segTerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:40:24.491314+00:00
-- url     : https://prove2.me/theorems/0d52a4b3-ec1c-5cad-a2c6-98f4680a251c
-- title:
--   Mult One: is Smooth pi Tensor seg Term
-- statement:
--   The Mult One construction uses the is Smooth pi Tensor seg Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/MultOne.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/MultOne.lean#L32-L34

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_90.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocle
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_73.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_MultOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.MultOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Pf1.SegRepC.MultOne.isSmooth_piTensor_segTerm {d l : ℕ} (σ : IrrRep (GL (Fin d) k)) :
    IsSmooth (piTensor (segTerm σ.ρ l)) := by sorry
