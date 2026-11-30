-- Prove2me | Theorems.hex_19.hex_b7.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_exists_qrGL
-- name    : GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qrGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:18:17.79213+00:00
-- url     : https://prove2.me/theorems/19b772b5-13cc-586c-91c8-98ecb7b6f6a2
-- title:
--   Refl List: exists qr GL
-- statement:
--   The Refl List construction uses the exists qr GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L126-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L126-L134

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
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
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)

theorem GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qrGL (hc : ∀ x, c (c x) = x) (hJ : ∀ i j, c (Jm j i) = Jm i j) {a : Fin M → R} {l k : R}
    (hu : IsUnit (hform c Jm a a)) (hl : l * c l = 1) (hk : k * hform c Jm a a = l - 1) :
    ∃ T : GL (Fin M) R, (T : Matrix (Fin M) (Fin M) R) = qr c Jm a k ∧ T ∈ UJ c Jm ∧
      IsQR c Jm (T : Matrix (Fin M) (Fin M) R) := by sorry
