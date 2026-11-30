-- Prove2me | Theorems.hex_35.hex_6e.Thm_GlobalTheory_T_dual_module_finite_projective
-- name    : GlobalTheory.T.dual_module_finite_projective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:18:13.624923+00:00
-- url     : https://prove2.me/theorems/356e2dd2-f36f-54a8-a833-dd398c43c8cd
-- title:
--   T: dual module finite projective
-- statement:
--   The T construction uses the dual module finite projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualModuleFiniteProjectiveStatement.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualModuleFiniteProjectiveStatement.lean#L5-L9

import Mathlib
import Definitions.hex_d6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjective
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dual_module_finite_projective : ∀ (R P : Type) [CommRing R] (f : R) [AddCommGroup P] [Module R P]
  [Module (Localization.Away f) P] [IsScalarTower R (Localization.Away f) P] [Module.Finite (Localization.Away f) P]
  [Module.Projective (Localization.Away f) P],
  Module.Finite (Localization.Away f) (P →ₗ[R] Localization.Away f) ∧ Module.Projective (Localization.Away f) (P →ₗ[R] Localization.Away f) := by sorry
