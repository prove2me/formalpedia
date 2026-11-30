-- Prove2me | Theorems.hex_08.hex_4a.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_pair_facts
-- name    : GlobalTheory.CompanionTheory.SaGen.NearPair.pair_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:15:47.229119+00:00
-- url     : https://prove2.me/theorems/084aeda7-5f65-540a-bdf0-8c2e46153f32
-- title:
--   Near Pair: pair facts
-- statement:
--   The Near Pair construction uses the pair facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L93-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L93-L114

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

theorem GlobalTheory.CompanionTheory.SaGen.NearPair.pair_facts (c : R →+* R) (hc : ∀ x, c (c x) = x) (Jm : Matrix (Fin M) (Fin M) R)
    (hJ : ∀ i j, c (Jm j i) = Jm i j) {a b : Fin M → R} {l ka kb : R} (hua : IsUnit (Formalism.UG.hform c Jm a a))
    (hub : IsUnit (Formalism.UG.hform c Jm b b)) (hl : l * c l = 1) (hka : ka * Formalism.UG.hform c Jm a a = l - 1)
    (hkb : kb * Formalism.UG.hform c Jm b b = c l - 1) :
    (qr c Jm a ka * qr c Jm b kb) * (qr c Jm b (c kb) * qr c Jm a (c ka)) = 1 ∧
    (qr c Jm b (c kb) * qr c Jm a (c ka)) * (qr c Jm a ka * qr c Jm b kb) = 1 ∧
    Formalism.UG.cT c (qr c Jm a ka * qr c Jm b kb) * Jm * (qr c Jm a ka * qr c Jm b kb) = Jm := by sorry
