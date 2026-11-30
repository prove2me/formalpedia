-- Prove2me | Theorems.hex_44.hex_70.Thm_GlobalTheory_MatCorner_mul_mem_span
-- name    : GlobalTheory.MatCorner.mul_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:23.488031+00:00
-- url     : https://prove2.me/theorems/447000f7-0314-5393-b888-8fc471f6cf58
-- title:
--   Mat Corner: mul mem span
-- statement:
--   The Mat Corner construction uses the mul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepMatrixCombinationKillingCharacters.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepMatrixCombinationKillingCharacters.lean#L22-L48

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_50.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepMatrixCombinationKillingCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory GlobalTheory.MatCorner
variable {Γ A : Type} [Group Γ] [CommRing A] {r : ℕ}

theorem GlobalTheory.MatCorner.mul_mem_span (ρ : Γ →* GL (Fin r) A) (χ : ℕ → (Γ →* Aˣ))
    {a b : Matrix (Fin r) (Fin r) A × (ℕ → A)}
    (ha : a ∈ Submodule.span A (Set.range (pairOf ρ χ)))
    (hb : b ∈ Submodule.span A (Set.range (pairOf ρ χ))) :
    a * b ∈ Submodule.span A (Set.range (pairOf ρ χ)) := by sorry
