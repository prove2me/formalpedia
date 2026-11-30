-- Prove2me | Theorems.hex_19.hex_56.Thm_GlobalTheory_CompanionTheory_OmKun_omKun_pushout
-- name    : GlobalTheory.CompanionTheory.OmKun.omKun_pushout
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:44:50.754426+00:00
-- url     : https://prove2.me/theorems/19564697-e97f-5fdc-884b-d158a79e5fbe
-- title:
--   Om Kun: om Kun pushout
-- statement:
--   The Om Kun construction uses the om Kun pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiCongrRightSingle.lean#L23-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiCongrRightSingle.lean#L23-L61

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_16.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBaseChangeEquiv
import Definitions.hex_a6.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorPowerSplit
import Definitions.hex_07.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerPushoutSplit
import Definitions.hex_ae.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEquivBaseChangeTensor
import Definitions.hex_88.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiCongrRightSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.Onto
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmKun

theorem GlobalTheory.CompanionTheory.OmKun.omKun_pushout (K A B R : Type) [CommRing K] [CommRing A] [CommRing B] [CommRing R]
    [Algebra K A] [Algebra K B] [Algebra K R] [Algebra A R] [Algebra B R]
    [IsScalarTower K A R] [IsScalarTower K B R] [Algebra.IsPushout K A B R] (c : ℕ) :
    ∃ e : (∀ a : Fin (c + 1), TensorProduct K (Om K A a) (Om K B (c - a))) ≃ₗ[K] Om K R c,
      ∀ (a : Fin (c + 1)) (g₀ : A) (g : Fin a → A) (h₀ : B) (h : Fin (c - a) → B),
        e (Pi.single a (form K g₀ g ⊗ₜ form K h₀ h)) = form K (algebraMap A R g₀ * algebraMap B R h₀)
          (Fin.append (fun k => algebraMap A R (g k)) (fun k => algebraMap B R (h k)) ∘
            Fin.cast (by have := a.2; omega)) := by sorry
