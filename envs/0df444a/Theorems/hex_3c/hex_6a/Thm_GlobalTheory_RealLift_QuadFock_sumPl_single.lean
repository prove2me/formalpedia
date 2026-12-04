-- Prove2me | Theorems.hex_3c.hex_6a.Thm_GlobalTheory_RealLift_QuadFock_sumPl_single
-- name    : GlobalTheory.RealLift.QuadFock.sumPl_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:25:09.184103+00:00
-- url     : https://prove2.me/theorems/3c6a2259-4a88-5bc7-a167-d9347138a8bf
-- title:
--   Quad Fock: sum Pl single
-- statement:
--   The Quad Fock construction uses the sum Pl single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L52-L60

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.QuadFock
variable {P Q R S : ℕ}

theorem GlobalTheory.RealLift.QuadFock.sumPl_single {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι) (M : Matrix (Ix P Q) (Ix R S) ℂ) :
    sumPl (V := fun _ : ι => Pol P Q R S) (fun w' => heisOp ((Pi.single w M : ι → Matrix (Ix P Q) (Ix R S) ℂ) w')) = atPl w (heisOp M) := by sorry
