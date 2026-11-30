-- Prove2me | Theorems.hex_41.hex_ba.Thm_GlobalTheory_SymplecticOrbit_cmat_inv_mul
-- name    : GlobalTheory.SymplecticOrbit.cmat_inv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:26:51.489808+00:00
-- url     : https://prove2.me/theorems/41ba3fd7-f914-4967-88df-69771f02c7c6
-- title:
--   Symplectic Orbit: cmat inv mul
-- statement:
--   The Symplectic Orbit construction uses the cmat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L17-L21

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

theorem GlobalTheory.SymplecticOrbit.cmat_inv_mul (γ : Sp g) : cmat γ⁻¹ * cmat γ = 1 := by sorry
