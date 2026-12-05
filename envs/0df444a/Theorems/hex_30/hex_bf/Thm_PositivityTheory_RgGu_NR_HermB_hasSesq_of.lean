-- Prove2me | Theorems.hex_30.hex_bf.Thm_PositivityTheory_RgGu_NR_HermB_hasSesq_of
-- name    : PositivityTheory.RgGu.NR.HermB.hasSesq_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:50:34.927505+00:00
-- url     : https://prove2.me/theorems/30bfc94a-f89f-5e71-8e1b-146aa9c2f1bb
-- title:
--   Herm B: has Sesq of
-- statement:
--   The Herm B construction uses the has Sesq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ThetaContra.lean#L45-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ThetaContra.lean#L45-L65

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_51.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverseStatement
import Definitions.hex_b8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFree
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_13.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNegStatement
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_61.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ThetaContra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil Zc Zc.Cos
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open PositivityTheory.RgGu.NR.HermB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgGu.NR.HermB.hasSesq_of {G V V₁ V₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (π : Representation ℂ G V)
    (π₁ : Representation ℂ G V₁) (π₂ : Representation ℂ G V₂) (hi : π.IsIrreducible) (e₁ : π.Equiv π₁)
    (hc : ConjEquiv π₁ π₂) (e₂ : π₂.Equiv (contra π)) : HasSesq π := by sorry
