-- Prove2me | Theorems.hex_0a.hex_7b.Thm_GlobalTheory_CompanionTheory_SaGen_PairList_conj_qr
-- name    : GlobalTheory.CompanionTheory.SaGen.PairList.conj_qr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:16:24.743625+00:00
-- url     : https://prove2.me/theorems/0a7bc263-7fa1-529f-8e54-aa6642fc98ec
-- title:
--   Pair List: conj qr
-- statement:
--   The Pair List construction uses the conj qr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReflectionsGenerateSubgroup.lean#L81-L86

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

theorem GlobalTheory.CompanionTheory.SaGen.PairList.conj_qr (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R) (g : GL (Fin M) R)
    (hg : g ∈ Formalism.UG.UJ c Jm) (a : Fin M → R) (k : R) :
    (g : Matrix (Fin M) (Fin M) R) * qr c Jm a k * ((g⁻¹ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) =
      qr c Jm ((g : Matrix (Fin M) (Fin M) R) *ᵥ a) k := by sorry
