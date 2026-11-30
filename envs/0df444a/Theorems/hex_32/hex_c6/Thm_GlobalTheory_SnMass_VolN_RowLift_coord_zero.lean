-- Prove2me | Theorems.hex_32.hex_c6.Thm_GlobalTheory_SnMass_VolN_RowLift_coord_zero
-- name    : GlobalTheory.SnMass.VolN.RowLift.coord_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:02:28.418002+00:00
-- url     : https://prove2.me/theorems/32c690b6-d37c-5eac-8f13-62c300f5519b
-- title:
--   Row Lift: coord zero
-- statement:
--   The Row Lift construction uses the coord zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LiftRowMiddleSpaceIntegralPoint.lean#L75-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LiftRowMiddleSpaceIntegralPoint.lean#L75-L88

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroupStatement
import Definitions.hex_9b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowIsometryEntriesInModelCoordinates
import Definitions.hex_32.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentAntidiagonalMemSkewLattice
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormallyUnramifiedRingOfIntegersIffDifferentIdea
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_8a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LiftRowMiddleSpaceIntegralPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.RowLift
variable {E : Type} [Field E]

theorem GlobalTheory.SnMass.VolN.RowLift.coord_zero {k r : ℕ} (σ : E →+* E) (τ : E →+* ℂ) (hτ : ∀ x, τ (σ x) = star (τ x))
    (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E)
    (B : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hB : Bᴴ * Hpk k r * B = J.map τ)
    (x x' : Fin (2 * r + k + 1) → E) (h0 : form σ J x x' = 0) (c : ℝ) (hc : c ≠ 0)
    (j : Fin (2 * r + k + 1)) (hx' : (B *ᵥ fun i => τ (x' i)) = (c : ℂ) • bvec j) :
    (Hpk k r *ᵥ (B *ᵥ fun i => τ (x i))) j = 0 := by sorry
