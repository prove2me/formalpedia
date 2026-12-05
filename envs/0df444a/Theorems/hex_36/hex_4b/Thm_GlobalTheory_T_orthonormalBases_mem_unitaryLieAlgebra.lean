-- Prove2me | Theorems.hex_36.hex_4b.Thm_GlobalTheory_T_orthonormalBases_mem_unitaryLieAlgebra
-- name    : GlobalTheory.T.orthonormalBases_mem_unitaryLieAlgebra
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:22:03.195594+00:00
-- url     : https://prove2.me/theorems/364b5ad4-b6b6-55fb-a172-12c1265f6231
-- title:
--   T: orthonormal Bases mem unitary Lie Algebra
-- statement:
--   The T construction uses the orthonormal Bases mem unitary Lie Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebraStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrthonormalBasesMemUnitaryLieAlgebraStatement.lean#L9-L10

import Mathlib
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.orthonormalBases_mem_unitaryLieAlgebra : ∀ (n : ℕ) (ε : Fin n → Bool), (∀ i, kB ε i ∈ lieSet ε) ∧ ∀ b, pB ε b ∈ lieSet ε := by sorry
