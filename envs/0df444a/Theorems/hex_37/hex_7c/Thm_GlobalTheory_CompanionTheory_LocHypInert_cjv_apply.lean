-- Prove2me | Theorems.hex_37.hex_7c.Thm_GlobalTheory_CompanionTheory_LocHypInert_cjv_apply
-- name    : GlobalTheory.CompanionTheory.LocHypInert.cjv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:13:37.69221+00:00
-- url     : https://prove2.me/theorems/377cbfac-b6df-515d-b6b1-829d3789193d
-- title:
--   Loc Hyp Inert: cjv apply
-- statement:
--   The Loc Hyp Inert construction uses the cjv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonsplitPlacePairEquiv.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonsplitPlacePairEquiv.lean#L21-L37

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_b3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonInert
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_1a.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonsplitPlacePairEquiv
import Theorems.hex_46.hex_92.Thm_Formalism_UG_Final_LocInert
import Theorems.hex_ff.hex_ae.Thm_GlobalTheory_CompanionTheory_LocInert_cjv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHypInert
open GlobalTheory.CompanionTheory.LocInert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.LocHypInert.cjv_apply (hC : CjEx) {w : Pl E} (hw : ¬ IsSplitAt w)
    (x : Av (w.under (𝓞 (maximalRealSubfield E)))) : evR hw (cjv _ x) = cj w (evR hw x) := by sorry
