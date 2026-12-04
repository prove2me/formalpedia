-- Prove2me | Theorems.hex_0e.hex_52.Thm_GlobalTheory_CompanionTheory_KunGlue_compMap_self
-- name    : GlobalTheory.CompanionTheory.KunGlue.compMap_self
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:13:39.288312+00:00
-- url     : https://prove2.me/theorems/0e52a26d-de05-5284-aa2b-40651ce18acd
-- title:
--   Kun Glue: comp Map self
-- statement:
--   The Kun Glue construction uses the comp Map self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethIsoProperSmooth.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethIsoProperSmooth.lean#L85-L90

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_78.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethIsoProperSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.KunGlue.compMap_self {ι : Type*} [DecidableEq ι] (N : ι → Type*) [∀ t, AddCommGroup (N t)] [∀ t, Module K (N t)]
    {A T W : Type*} [AddCommGroup A] [Module K A] [AddCommGroup T] [Module K T] [AddCommGroup W] [Module K W]
    (ρ : A ≃ₗ[K] T) (e : (⨁ t, N t) ≃ₗ[K] T) (t₀ : ι) (g : N t₀ →ₗ[K] W) (x : A) (w : N t₀)
    (hx : ρ x = e (DirectSum.lof K ι N t₀ w)) : compMap N ρ e t₀ g x = g w := by sorry
