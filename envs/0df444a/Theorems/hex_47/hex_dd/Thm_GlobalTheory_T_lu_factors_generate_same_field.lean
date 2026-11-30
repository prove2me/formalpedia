-- Prove2me | Theorems.hex_47.hex_dd.Thm_GlobalTheory_T_lu_factors_generate_same_field
-- name    : GlobalTheory.T.lu_factors_generate_same_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:32:14.829139+00:00
-- url     : https://prove2.me/theorems/47dd3378-30f4-4643-8a28-3fe45620fd56
-- title:
--   T: lu factors generate same field
-- statement:
--   The T construction uses the lu factors generate same field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LuFactorsGenerateSameFieldStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LuFactorsGenerateSameFieldStatement.lean#L5-L6

import Mathlib
import Definitions.hex_1d.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuFactorsGenerateSameField
import Mathlib
import Definitions.hex_24.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuFactorsGenerateSameFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lu_factors_generate_same_field : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n : ℕ) (A : Matrix (Fin n) (Fin n) K) (u v w : Matrix (Fin n) (Fin n) L), A.det ≠ 0 → (∀ k, u k k = 1) → (∀ l k, l < k → u l k = 0) → (∀ k, v k k = 1) → (∀ l k, l < k → v l k = 0) → (∀ l k, k < l → w l k = 0) → (∀ k, w k k ≠ 0) → A.map (algebraMap K L) * u = v * w → IntermediateField.adjoin K (Set.range fun p : Fin n × Fin n => u p.1 p.2) = IntermediateField.adjoin K (Set.range fun p : Fin n × Fin n => v p.1 p.2) := by sorry
