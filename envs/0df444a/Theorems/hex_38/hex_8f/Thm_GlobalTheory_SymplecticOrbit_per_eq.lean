-- Prove2me | Theorems.hex_38.hex_8f.Thm_GlobalTheory_SymplecticOrbit_per_eq
-- name    : GlobalTheory.SymplecticOrbit.per_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:11:10.509112+00:00
-- url     : https://prove2.me/theorems/388f1139-b4c2-4cf1-b6ce-9ad53462f892
-- title:
--   Symplectic Orbit: per eq
-- statement:
--   The Symplectic Orbit construction uses the per eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L144-L148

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

theorem GlobalTheory.SymplecticOrbit.per_eq (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) :
    per τ x = (fun i => (x i : ℂ)) ᵥ* fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) := by sorry
