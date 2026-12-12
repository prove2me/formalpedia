-- Prove2me | Theorems.hex_24.hex_9b.Thm_GlobalTheory_Poinc_Cells_linearMap_eq_of_eq_on_residues
-- name    : GlobalTheory.Poinc.Cells.linearMap_eq_of_eq_on_residues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:52:22.896462+00:00
-- url     : https://prove2.me/theorems/249bcab1-7f9d-5655-95b6-db87526972ea
-- title:
--   Cells: linear Map eq of eq on residues
-- statement:
--   The Cells construction uses the linear Map eq of eq on residues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L25-L57

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_14.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothConeStatement
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedForm
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesSiegelLevelStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Cells

theorem GlobalTheory.Poinc.Cells.linearMap_eq_of_eq_on_residues : ∀ (N : ℕ), 2 ≤ N → ∀ (r : ℕ) (e₁ e₂ : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) (V : Set (Fin r → ℤ)),
    (∀ x : Fin r → ℤ, ∃ v ∈ V, ∀ i, ((v i : ℤ) : ZMod N) = (x i : ZMod N)) → (∀ v ∈ V, e₁ v = e₂ v) → e₁ = e₂ := by sorry
