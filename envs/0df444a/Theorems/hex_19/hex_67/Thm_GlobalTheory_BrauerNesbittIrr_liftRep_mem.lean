-- Prove2me | Theorems.hex_19.hex_67.Thm_GlobalTheory_BrauerNesbittIrr_liftRep_mem
-- name    : GlobalTheory.BrauerNesbittIrr.liftRep_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:34:20.120655+00:00
-- url     : https://prove2.me/theorems/196745b1-8fa1-5c1f-bae7-6f3aa37ba7a3
-- title:
--   Brauer Nesbitt Irr: lift Rep mem
-- statement:
--   The Brauer Nesbitt Irr construction uses the lift Rep mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrredOfCharpolyEq.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrredOfCharpolyEq.lean#L20-L29

import Mathlib
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEq
import Definitions.hex_b7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrredOfCharpolyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
noncomputable section
open GlobalTheory GlobalTheory.BrauerNesbittIrr
open Matrix
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}

theorem GlobalTheory.BrauerNesbittIrr.liftRep_mem (ρ : Γ →* GL (Fin a) k) (W : Submodule k (Fin a → k))
    (hW : ∀ g, ∀ x ∈ W, (ρ g : Matrix (Fin a) (Fin a) k) *ᵥ x ∈ W) (α : MonoidAlgebra k Γ) :
    ∀ x ∈ W, liftRep ρ α *ᵥ x ∈ W := by sorry
