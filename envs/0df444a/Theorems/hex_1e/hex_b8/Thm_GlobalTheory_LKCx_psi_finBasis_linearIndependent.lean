-- Prove2me | Theorems.hex_1e.hex_b8.Thm_GlobalTheory_LKCx_psi_finBasis_linearIndependent
-- name    : GlobalTheory.LKCx.psi_finBasis_linearIndependent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:19:23.269135+00:00
-- url     : https://prove2.me/theorems/1eb83128-f711-569c-b33b-3d8e1c6eb9ec
-- title:
--   LKCx: psi fin Basis linear Independent
-- statement:
--   The LKCx construction uses the psi fin Basis linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIntersectionEqualsPointsIntegral.lean#L33-L60

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_0b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIntersectionEqualsPointsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.psi_finBasis_linearIndependent (G : HTGroup p) (w : InfinitePlace G.F) :
    LinearIndependent ℂ (fun s => G.psi w (Module.finBasis G.F G.C s)) := by sorry
