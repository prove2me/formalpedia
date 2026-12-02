-- Prove2me | Theorems.hex_0b.hex_c7.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_OmlInj_allE_mem
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.OmlInj.allE_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:38:43.596517+00:00
-- url     : https://prove2.me/theorems/0bc7b649-d72c-5a2e-a5da-e98be65e2fc0
-- title:
--   Oml Inj: all E mem
-- statement:
--   The Oml Inj construction uses the all E mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeFormsMapInjective.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeFormsMapInjective.lean#L21-L22

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_3d.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerFreeConeRingStatement
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_a5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.OmlInj
open scoped TensorProduct
open GlobalTheory.TopForm

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.OmlInj.allE_mem {n d : ℕ} (S : Finset (Fin d)) : allE n d ∈ (cone S : AddSubmonoid (Gam n d)) := by sorry
