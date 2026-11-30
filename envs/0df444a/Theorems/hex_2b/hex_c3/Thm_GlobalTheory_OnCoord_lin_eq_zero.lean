-- Prove2me | Theorems.hex_2b.hex_c3.Thm_GlobalTheory_OnCoord_lin_eq_zero
-- name    : GlobalTheory.OnCoord.lin_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:07:12.956866+00:00
-- url     : https://prove2.me/theorems/2bc3db0e-f2d2-53a3-b2b0-af1b6e70846c
-- title:
--   On Coord: lin eq zero
-- statement:
--   The On Coord construction uses the lin eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordsAlongOrthonormalRealSubfieldBasis.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordsAlongOrthonormalRealSubfieldBasis.lean#L60-L80

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.OnCoord
variable {D : D7}

theorem GlobalTheory.OnCoord.lin_eq_zero (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {N N' : ℕ} (f : VC D N N' →ₗ[ℂ] ℂ)
    (h : ∀ y, f (embV D (tor0 D cc δ) y) = 0) (z : VC D N N') : f z = 0 := by sorry
