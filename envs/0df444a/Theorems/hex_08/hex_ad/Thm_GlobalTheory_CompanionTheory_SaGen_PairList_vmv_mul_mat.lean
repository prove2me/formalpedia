-- Prove2me | Theorems.hex_08.hex_ad.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_vmv_mul_mat
-- name    : GlobalTheory.CompanionTheory.SaGen.PairList.vmv_mul_mat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:12:38.465609+00:00
-- url     : https://prove2.me/theorems/08ad7558-e9a0-59f4-a8cf-a07d24e8d9b9
-- title:
--   Pair List: vmv mul mat
-- statement:
--   The Pair List construction uses the vmv mul mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L31-L34

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_ce.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.PairList
open Matrix
variable {R : Type} [CommRing R] {M : ℕ}

theorem GlobalTheory.CompanionTheory.SaGen.PairList.vmv_mul_mat (A : Matrix (Fin M) (Fin M) R) (u v : Fin M → R) :
    vecMulVec u v * A = vecMulVec u (v ᵥ* A) := by sorry
