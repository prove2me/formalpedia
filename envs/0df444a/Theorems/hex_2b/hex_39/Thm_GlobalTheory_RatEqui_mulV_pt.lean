-- Prove2me | Theorems.hex_2b.hex_39.Thm_GlobalTheory_RatEqui_mulV_pt
-- name    : GlobalTheory.RatEqui.mulV_pt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:41.002449+00:00
-- url     : https://prove2.me/theorems/2b393080-a9b8-4666-b42b-d9725ea21420
-- title:
--   Rat Equi: mul V pt
-- statement:
--   The Rat Equi construction uses the mul V pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MulVSubRight.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MulVSubRight.lean#L93-L101

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Matrix
noncomputable section
open GlobalTheory GlobalTheory.RatEqui
variable (D : D7) {N N' : ℕ}

theorem GlobalTheory.RatEqui.mulV_pt (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (M' : Matrix (Fin N') (Fin N') D.host.E)
    (M : Matrix (Fin N) (Fin N) D.host.E) (z : Matrix (Fin N') (Fin N) D.host.E) :
    mulV D M' M (pt D (tor0 D cc δ) δ z) = pt D (tor0 D cc δ) δ (M' * z * M) := by sorry
