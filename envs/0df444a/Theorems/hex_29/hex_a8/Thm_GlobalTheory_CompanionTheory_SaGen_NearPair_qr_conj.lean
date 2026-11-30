-- Prove2me | Theorems.hex_29.hex_a8.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_qr_conj
-- name    : GlobalTheory.CompanionTheory.SaGen.NearPair.qr_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:15:50.595531+00:00
-- url     : https://prove2.me/theorems/29a87735-03f9-5c1f-8233-6f6ce54a8227
-- title:
--   Near Pair: qr conj
-- statement:
--   The Near Pair construction uses the qr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L78-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L78-L91

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {R : Type} [CommRing R] {M : ℕ}

theorem GlobalTheory.CompanionTheory.SaGen.NearPair.qr_conj (c : R →+* R) (hc : ∀ x, c (c x) = x) (Jm : Matrix (Fin M) (Fin M) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) {a : Fin M → R} {l k : R} (hu : IsUnit (Formalism.UG.hform c Jm a a))
    (hl : l * c l = 1) (hk : k * Formalism.UG.hform c Jm a a = l - 1) :
    qr c Jm a k * qr c Jm a (c k) = 1 ∧ qr c Jm a (c k) * qr c Jm a k = 1 := by sorry
