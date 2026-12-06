-- Prove2me | Theorems.hex_42.hex_2a.Thm_GlobalTheory_T_base_theta_vector_is_vacuum_even_ranks
-- name    : GlobalTheory.T.base_theta_vector_is_vacuum_even_ranks
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:55:25.008561+00:00
-- url     : https://prove2.me/theorems/422a34c5-41de-5c0b-8f82-ec64095de946
-- title:
--   T: base theta vector is vacuum even ranks
-- statement:
--   The T construction uses the base theta vector is vacuum even ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseThetaVectorIsVacuumEvenRanksStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseThetaVectorIsVacuumEvenRanksStatement.lean#L7-L8

import Mathlib
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanks
import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_6c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanksStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.base_theta_vector_is_vacuum_even_ranks : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), TaylorLogMetric.adm1 D → GL3Theta.InducedCMType D → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.kc.YFinite → ∀ N N' : ℕ, Even N → Even N' → StandardLatticesGL3.ThetaVectorUpToUnits D (TaylorLogMetric.tor0 D cc δ) (B.ω₀ / 2) (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N') (B.thZero N N') := by sorry
