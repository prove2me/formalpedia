-- Prove2me | Theorems.hex_2d.hex_2e.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_exists_step
-- name    : GlobalTheory.CompanionTheory.SaGen.ReflList.exists_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:29:44.5197+00:00
-- url     : https://prove2.me/theorems/2d2e4c75-5f37-4aa4-8414-7b934d6169a2
-- title:
--   Refl List: exists step
-- statement:
--   The Refl List construction uses the exists step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L136-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L136-L214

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

theorem GlobalTheory.CompanionTheory.SaGen.ReflList.exists_step (hc : ∀ x, c (c x) = x) (hN : NormOneGen c) (hJ : ∀ i j, c (Jm j i) = Jm i j)
    (e : Fin M → Fin M → R) (ho : ∀ i j, i ≠ j → hform c Jm (e i) (e j) = 0)
    (hu : ∀ i, IsUnit (hform c Jm (e i) (e i))) (x : GL (Fin M) R) (hx : x ∈ UJ c Jm) (k : Fin M)
    (hfix : ∀ i : Fin M, i < k → (x : Matrix (Fin M) (Fin M) R) *ᵥ e i = e i) :
    ∃ T₂ T₁ : GL (Fin M) R, (T₂ ∈ UJ c Jm ∧ IsQR c Jm (T₂ : Matrix (Fin M) (Fin M) R)) ∧
      (T₁ ∈ UJ c Jm ∧ IsQR c Jm (T₁ : Matrix (Fin M) (Fin M) R)) ∧
      ∀ i : Fin M, i ≤ k → ((T₂ * T₁ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) *ᵥ e i =
        (x : Matrix (Fin M) (Fin M) R) *ᵥ e i := by sorry
