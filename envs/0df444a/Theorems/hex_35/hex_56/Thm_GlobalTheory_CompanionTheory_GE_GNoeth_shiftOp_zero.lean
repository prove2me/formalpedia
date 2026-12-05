-- Prove2me | Theorems.hex_35.hex_56.Thm_GlobalTheory_CompanionTheory_GE_GNoeth_shiftOp_zero
-- name    : GlobalTheory.CompanionTheory.GE.GNoeth.shiftOp_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T21:00:00.835372+00:00
-- url     : https://prove2.me/theorems/3556e45b-d4af-5c27-85e1-4c6eb1b936c9
-- title:
--   GNoeth: shift Op zero
-- statement:
--   The GNoeth construction uses the shift Op zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedNoetherian.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedNoetherian.lean#L32-L39

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_4d.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DirectSum
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.GNoeth
variable {R : Type} [CommRing R] {M : ℕ → Type} [∀ e, AddCommGroup (M e)] [∀ e, Module R (M e)]

theorem GlobalTheory.CompanionTheory.GE.GNoeth.shiftOp_zero (T : ∀ e, M e →ₗ[R] M (e + 1)) (y : ⨁ e, M e) :
    shiftOp T y 0 = 0 := by sorry
