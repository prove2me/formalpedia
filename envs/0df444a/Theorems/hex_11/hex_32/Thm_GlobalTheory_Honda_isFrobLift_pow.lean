-- Prove2me | Theorems.hex_11.hex_32.Thm_GlobalTheory_Honda_isFrobLift_pow
-- name    : GlobalTheory.Honda.isFrobLift_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:25:53.95843+00:00
-- url     : https://prove2.me/theorems/1132f630-5e61-4926-be92-bbd2632496bc
-- title:
--   Honda: is Frob Lift pow
-- statement:
--   The Honda construction uses the is Frob Lift pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PowPrimePowSubFrobeniusTwistNormLe.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PowPrimePowSubFrobeniusTwistNormLe.lean#L21-L40

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_74.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.isFrobLift_pow (l : ℕ) (σ : K →+* K) (hU : Unr K l σ) (i : ℕ) :
    Formalism.G.IsFrobLift l (l ^ i) (σ ^ i) ∧ ∀ x : K, ‖(σ ^ i) x‖ = ‖x‖ := by sorry
