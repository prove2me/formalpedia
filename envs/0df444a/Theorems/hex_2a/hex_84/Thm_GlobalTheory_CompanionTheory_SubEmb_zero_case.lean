-- Prove2me | Theorems.hex_2a.hex_84.Thm_GlobalTheory_CompanionTheory_SubEmb_zero_case
-- name    : GlobalTheory.CompanionTheory.SubEmb.zero_case
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:28:07.331549+00:00
-- url     : https://prove2.me/theorems/2a84cf14-1354-52d2-999a-1deaecfd74d2
-- title:
--   Sub Emb: zero case
-- statement:
--   The Sub Emb construction uses the zero case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInjectiveOfSubsingleton.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsInjectiveOfSubsingleton.lean#L39-L46

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfIsSubquotient
import Definitions.hex_44.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdMapInjective
import Definitions.hex_48.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMapLaw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInjectiveOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubEmb

theorem GlobalTheory.CompanionTheory.SubEmb.zero_case {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin 0) k) V) (hi : π.IsIrreducible)
    (x : Fin 0 → IrrGL k) (hd : ∑ a, (x a).1 = 0) :
    ∃ φ : π.IntertwiningMap (prodIrr x hd), Function.Injective φ := by sorry
