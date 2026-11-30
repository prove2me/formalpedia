-- Prove2me | Theorems.hex_3b.hex_1f.Thm_GlobalTheory_SymplecticOrbit_cmat_mul_fromRows_inv
-- name    : GlobalTheory.SymplecticOrbit.cmat_mul_fromRows_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:27:02.141804+00:00
-- url     : https://prove2.me/theorems/3b1fd657-823d-4819-9efb-57ac9771cddb
-- title:
--   Symplectic Orbit: cmat mul from Rows inv
-- statement:
--   The Symplectic Orbit construction uses the cmat mul from Rows inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L115-L118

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

theorem GlobalTheory.SymplecticOrbit.cmat_mul_fromRows_inv (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    cmat γ * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) * (den γ τ)⁻¹ = fromRows (moeb γ τ) (1 : Matrix (Fin g) (Fin g) ℂ) := by sorry
