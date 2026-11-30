-- Prove2me | Theorems.hex_13.hex_8a.Thm_GlobalTheory_CompanionTheory_AdmDict_fixed_eq_fixedVectors
-- name    : GlobalTheory.CompanionTheory.AdmDict.fixed_eq_fixedVectors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:08.016135+00:00
-- url     : https://prove2.me/theorems/138adb5a-09ec-5767-8c5d-fefd7b82d962
-- title:
--   Adm Dict: fixed eq fixed Vectors
-- statement:
--   The Adm Dict construction uses the fixed eq fixed Vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FixedEqFixedVectors.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FixedEqFixedVectors.lean#L6-L14

import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmDict

theorem GlobalTheory.CompanionTheory.AdmDict.fixed_eq_fixedVectors {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) :
    GlobalTheory.PRep.fixed ρ K = GroundTheory.Automorphic.fixedVectors ρ K := by sorry
