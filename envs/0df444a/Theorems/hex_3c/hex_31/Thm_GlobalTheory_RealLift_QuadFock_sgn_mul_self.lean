-- Prove2me | Theorems.hex_3c.hex_31.Thm_GlobalTheory_RealLift_QuadFock_sgn_mul_self
-- name    : GlobalTheory.RealLift.QuadFock.sgn_mul_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:24:36.850704+00:00
-- url     : https://prove2.me/theorems/3c3188ab-81ed-5edf-9851-5e80ea7bb743
-- title:
--   Quad Fock: sgn mul self
-- statement:
--   The Quad Fock construction uses the sgn mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean#L73-L74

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

theorem GlobalTheory.RealLift.QuadFock.sgn_mul_self (a : Ix P Q) (b : Ix R S) : sgn a b * sgn a b = 1 := by sorry
