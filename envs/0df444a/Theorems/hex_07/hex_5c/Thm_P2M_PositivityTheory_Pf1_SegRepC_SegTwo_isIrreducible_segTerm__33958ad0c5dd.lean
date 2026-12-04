-- Prove2me | Theorems.hex_07.hex_5c.Thm_P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isIrreducible_segTerm__33958ad0c5dd
-- name    : P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isIrreducible_segTerm__33958ad0c5dd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:10:19.045786+00:00
-- url     : https://prove2.me/theorems/075c3cea-65ce-5cdf-8bb8-a6ccab5e3f35
-- title:
--   P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Irreducible seg Term  33958ad0c5dd: P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Irreducible seg Term  33958ad0c5dd
-- statement:
--   The P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Irreducible seg Term  33958ad0c5dd construction uses the P2 M Positivity Theory Pf1 Seg Rep C Seg Two is Irreducible seg Term  33958ad0c5dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/HasFiniteLengthJacSub.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/SegmentJacquetSubquotients/HasFiniteLengthJacSub.lean#L32-L34

import Mathlib
import Definitions.hex_59.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegTwo
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_53.hex_5d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_IsIrreduciblePiTensorSegTerm
import Definitions.hex_43.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SocleOfMultiplicityOne
import Definitions.hex_e4.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIrrRepInjective
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_90.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocle
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_6b.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_HasFiniteLengthJacSub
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
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isIrreducible_segTerm__33958ad0c5dd {d l : ℕ} (σ : IrrRep (GL (Fin d) k)) (a : Fin l) :
    (segTerm σ.ρ l a).IsIrreducible := by sorry

alias «PositivityTheory».«Pf1».«SegRepC».«SegTwo».«isIrreducible_segTerm'» := P2M_PositivityTheory_Pf1_SegRepC_SegTwo_isIrreducible_segTerm__33958ad0c5dd
