-- Prove2me | Theorems.hex_16.hex_b0.Thm_GlobalTheory_HWL_TensorWitt_tiltWitt_eq_zero_of_prime_mul_eq_zero
-- name    : GlobalTheory.HWL.TensorWitt.tiltWitt_eq_zero_of_prime_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:09:27.548436+00:00
-- url     : https://prove2.me/theorems/16b0f3d6-ad27-5485-92ed-d7db82b84ea2
-- title:
--   Tensor Witt: tilt Witt eq zero of prime mul eq zero
-- statement:
--   The Tensor Witt construction uses the tilt Witt eq zero of prime mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltWittEqZeroOfPrimeMulEqZero.lean#L99-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltWittEqZeroOfPrimeMulEqZero.lean#L99-L106

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.TensorWitt
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.HWL.TensorWitt.tiltWitt_eq_zero_of_prime_mul_eq_zero (x : WCb l) (h : ((l : ℕ) : WCb l) * x = 0) : x = 0 := by sorry
