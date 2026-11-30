-- Prove2me | Theorems.hex_46.hex_7c.Thm_GlobalTheory_dvr_fg_module_structure
-- name    : GlobalTheory.dvr_fg_module_structure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:36.790033+00:00
-- url     : https://prove2.me/theorems/467cb19d-9cd3-4a4c-a6aa-783dedb2b0bb
-- title:
--   Global Theory: dvr fg module structure
-- statement:
--   The Global Theory construction uses the dvr fg module structure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivDvrFgModuleStructure.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivDvrFgModuleStructure.lean#L7-L22

import Mathlib
import Definitions.hex_1f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivDvrFgModuleStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsDiscreteValuationRing

theorem GlobalTheory.dvr_fg_module_structure : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (M : Type) [AddCommGroup M] [Module O M] [Module.Finite O M], ∃ (n m : ℕ) (e : Fin m → ℕ),
    Nonempty (M ≃ₗ[O] (Fin n → O) × ((i : Fin m) → O ⧸ IsLocalRing.maximalIdeal O ^ e i)) := by sorry
