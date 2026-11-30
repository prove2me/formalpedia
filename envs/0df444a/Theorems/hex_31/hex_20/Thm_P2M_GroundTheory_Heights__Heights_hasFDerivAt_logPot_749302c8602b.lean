-- Prove2me | Theorems.hex_31.hex_20.Thm_P2M_GroundTheory_Heights__Heights_hasFDerivAt_logPot_749302c8602b
-- name    : P2M_GroundTheory_Heights__Heights_hasFDerivAt_logPot_749302c8602b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:02.683197+00:00
-- url     : https://prove2.me/theorems/312005be-a3c0-5aaa-b312-ca110d583cb8
-- title:
--   P2 M Ground Theory Heights  Heights has FDeriv At log Pot 749302c8602b: P2 M Ground Theory Heights  Heights has FDeriv At log Pot 749302c8602b
-- statement:
--   The P2 M Ground Theory Heights  Heights has FDeriv At log Pot 749302c8602b construction uses the P2 M Ground Theory Heights  Heights has FDeriv At log Pot 749302c8602b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L63-L67

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_hasFDerivAt_logPot_749302c8602b (z : Fin N → ℂ) :
    HasFDerivAt (fun u => ((Real.log (1 + normSqSum u) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((1 + normSqSum z)⁻¹ • dNormSqSum z)) z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«hasFDerivAt_logPot» := P2M_GroundTheory_Heights__Heights_hasFDerivAt_logPot_749302c8602b
