-- Prove2me | Theorems.hex_3c.hex_25.Thm_Reformulated_AutPerF_smul_wittToOCK
-- name    : Reformulated.AutPerF.smul_wittToOCK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:12:45.943811+00:00
-- url     : https://prove2.me/theorems/3c25991d-7b09-42fc-8fed-be877836dcd7
-- title:
--   Aut Per F: smul witt To OCK
-- statement:
--   The Aut Per F construction uses the smul witt To OCK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/PadicField.lean#L76-L77

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f0.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Residue
import Definitions.hex_b8.hex_8b.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Coefficients
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable (p : ℕ) [Fact p.Prime]
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharZero K] [Fact (‖(p : K)‖ < 1)]
  [IsDiscreteValuationRing (unitBall K)] [CharP (ResK K) p] [PerfectRing (ResK K) p]

theorem Reformulated.AutPerF.smul_wittToOCK (g : GalK K) (a : WittVector p (ResK K)) :
    g • wittToOCK p K a = wittToOCK p K a := by sorry
