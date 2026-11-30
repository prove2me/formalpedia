-- Prove2me | Theorems.hex_19.hex_5a.Thm_GlobalTheory_KZ_PolAct_subst_mem
-- name    : GlobalTheory.KZ.PolAct.subst_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:51.826818+00:00
-- url     : https://prove2.me/theorems/195ad03b-122e-4cc1-a2f4-79a3981e022b
-- title:
--   Pol Act: subst mem
-- statement:
--   The Pol Act construction uses the subst mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMatrixActionMemHomogeneousPolyFunctions.lean#L111-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMatrixActionMemHomogeneousPolyFunctions.lean#L111-L135

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.PolAct
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
open scoped MatrixGroups TensorProduct
open Matrix
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem GlobalTheory.KZ.PolAct.subst_mem {A : Submodule R M} {w : ℕ} (φ : M →ₗ[R] M)
    (hφ : ∀ a ∈ A, φ a ∈ A)
    (m : Matrix (Fin 2) (Fin 2) R) {b : (Fin 2 → R) → M}
    (hb : b ∈ _root_.GlobalTheory.KZ.PolAct.homF A w) :
    (fun u => φ (b (m *ᵥ u))) ∈ _root_.GlobalTheory.KZ.PolAct.homF A w := by sorry
