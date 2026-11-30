-- Prove2me | Theorems.hex_10.hex_38.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_qr_mul
-- name    : GlobalTheory.CompanionTheory.SaGen.PairList.qr_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:12:36.781398+00:00
-- url     : https://prove2.me/theorems/1038402f-d15d-55f5-ab9d-04d2e5f6c555
-- title:
--   Pair List: qr mul
-- statement:
--   The Pair List construction uses the qr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L43-L49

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

theorem GlobalTheory.CompanionTheory.SaGen.PairList.qr_mul (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R) (a : Fin M → R) (k₁ k₂ : R) :
    qr c Jm a k₁ * qr c Jm a k₂ = qr c Jm a (k₁ + k₂ + k₁ * k₂ * Formalism.UG.hform c Jm a a) := by sorry
