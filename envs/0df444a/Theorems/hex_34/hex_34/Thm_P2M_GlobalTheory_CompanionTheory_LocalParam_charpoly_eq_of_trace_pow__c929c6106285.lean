-- Prove2me | Theorems.hex_34.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow__c929c6106285
-- name    : P2M_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow__c929c6106285
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:56:25.019917+00:00
-- url     : https://prove2.me/theorems/3434daf7-cfb4-5b3d-91c4-a2ed0455f4a7
-- title:
--   P2 M Global Theory Companion Theory Local Param charpoly eq of trace pow  c929c6106285: P2 M Global Theory Companion Theory Local Param charpoly eq of trace pow  c929c6106285
-- statement:
--   The P2 M Global Theory Companion Theory Local Param charpoly eq of trace pow  c929c6106285 construction uses the P2 M Global Theory Companion Theory Local Param charpoly eq of trace pow  c929c6106285 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L101-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L101-L109

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam

theorem P2M_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow__c929c6106285 {n : ℕ} (f f' : Module.End ℂ (Fin n → ℂ))
    (h : ∀ j : ℕ, 0 < j → LinearMap.trace ℂ _ (f ^ j) = LinearMap.trace ℂ _ (f' ^ j)) :
    f.charpoly = f'.charpoly := by sorry

alias «GlobalTheory».«CompanionTheory».«LocalParam».«charpoly_eq_of_trace_pow'» := P2M_GlobalTheory_CompanionTheory_LocalParam_charpoly_eq_of_trace_pow__c929c6106285
