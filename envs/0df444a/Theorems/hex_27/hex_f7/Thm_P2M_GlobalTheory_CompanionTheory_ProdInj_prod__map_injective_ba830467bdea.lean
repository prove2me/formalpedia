-- Prove2me | Theorems.hex_27.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_ProdInj_prod__map_injective_ba830467bdea
-- name    : P2M_GlobalTheory_CompanionTheory_ProdInj_prod__map_injective_ba830467bdea
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:58:25.872158+00:00
-- url     : https://prove2.me/theorems/27f74f17-3f8e-5bc7-8c3a-497a8738dc63
-- title:
--   P2 M Global Theory Companion Theory Prod Inj prod  map injective ba830467bdea: P2 M Global Theory Companion Theory Prod Inj prod  map injective ba830467bdea
-- statement:
--   The P2 M Global Theory Companion Theory Prod Inj prod  map injective ba830467bdea construction uses the P2 M Global Theory Companion Theory Prod Inj prod  map injective ba830467bdea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdMapInjective.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdMapInjective.lean#L10-L16

import Mathlib
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_44.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdInj

theorem P2M_GlobalTheory_CompanionTheory_ProdInj_prod__map_injective_ba830467bdea : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (U U' W : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) U) (σ' : Representation ℂ (GL (Fin r) k) U') (ρ : Representation ℂ (GL (Fin t) k) W) (f : σ.IntertwiningMap σ'), Function.Injective f → ∃ F : (prod₂ σ ρ).IntertwiningMap (prod₂ σ' ρ), Function.Injective F := by sorry

alias «GlobalTheory».«CompanionTheory».«ProdInj».«prod₂_map_injective» := P2M_GlobalTheory_CompanionTheory_ProdInj_prod__map_injective_ba830467bdea
