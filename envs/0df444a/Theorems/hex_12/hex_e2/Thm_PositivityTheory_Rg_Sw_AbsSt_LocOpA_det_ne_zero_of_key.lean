-- Prove2me | Theorems.hex_12.hex_e2.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_ne_zero_of_key
-- name    : PositivityTheory.Rg.Sw.AbsSt.LocOpA.det_ne_zero_of_key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:08:01.690278+00:00
-- url     : https://prove2.me/theorems/12e25f4e-b3f0-5d12-af0e-69599b82bcc7
-- title:
--   Loc Op A: det ne zero of key
-- statement:
--   The Loc Op A construction uses the det ne zero of key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpA.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/LocOpA.lean#L48-L59

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.LocOpA.det_ne_zero_of_key {P Q : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hc : c ≠ 0) (hk : Pᴴ * Q - Qᴴ * P = c • 1) :
    Q.det ≠ 0 := by sorry
