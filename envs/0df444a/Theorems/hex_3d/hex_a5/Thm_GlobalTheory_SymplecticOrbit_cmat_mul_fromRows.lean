-- Prove2me | Theorems.hex_3d.hex_a5.Thm_GlobalTheory_SymplecticOrbit_cmat_mul_fromRows
-- name    : GlobalTheory.SymplecticOrbit.cmat_mul_fromRows
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:26:47.297848+00:00
-- url     : https://prove2.me/theorems/3da535ae-f0b6-4d15-a788-42b34adede45
-- title:
--   Symplectic Orbit: cmat mul from Rows
-- statement:
--   The Symplectic Orbit construction uses the cmat mul from Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L32-L41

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

theorem GlobalTheory.SymplecticOrbit.cmat_mul_fromRows (γ : Sp g) (τ : Matrix (Fin g) (Fin g) ℂ) :
    cmat γ * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) =
      fromRows (γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) * τ +
        γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ))) (den γ τ) := by sorry
