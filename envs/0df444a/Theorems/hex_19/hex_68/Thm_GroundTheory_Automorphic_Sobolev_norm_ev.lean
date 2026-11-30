-- Prove2me | Theorems.hex_19.hex_68.Thm_GroundTheory_Automorphic_Sobolev_norm_ev
-- name    : GroundTheory.Automorphic.Sobolev.norm_ev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:50:34.001954+00:00
-- url     : https://prove2.me/theorems/1968dff0-994d-413e-8860-0b257d258b28
-- title:
--   Sobolev: norm ev
-- statement:
--   The Sobolev construction uses the norm ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoBasic.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoBasic.lean#L50-L51

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.norm_ev (i : Fin n) : ‖ev i‖ = 1 := by sorry
