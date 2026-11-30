-- Prove2me | Theorems.hex_00.hex_7c.Thm_GlobalTheory_SymplecticOrbit_moeb_inj
-- name    : GlobalTheory.SymplecticOrbit.moeb_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:11.523036+00:00
-- url     : https://prove2.me/theorems/007cbad9-2f5b-479b-8716-35f96c372eeb
-- title:
--   Symplectic Orbit: moeb inj
-- statement:
--   The Symplectic Orbit construction uses the moeb inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L160-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L160-L170

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}

theorem GlobalTheory.SymplecticOrbit.moeb_inj (γ : Sp g) {τ σ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) (hσ : IsSiegel σ)
    (h : moeb γ τ = moeb γ σ) : τ = σ := by sorry
