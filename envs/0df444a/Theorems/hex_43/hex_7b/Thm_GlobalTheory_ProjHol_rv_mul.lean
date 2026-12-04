-- Prove2me | Theorems.hex_43.hex_7b.Thm_GlobalTheory_ProjHol_rv_mul
-- name    : GlobalTheory.ProjHol.rv_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:07.428155+00:00
-- url     : https://prove2.me/theorems/437b09b8-89e8-5d8d-8993-ed7d4d89bc96
-- title:
--   Proj Hol: rv mul
-- statement:
--   The Proj Hol construction uses the rv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNhdsNEInChart.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNhdsNEInChart.lean#L27-L29

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
variable {N : ℕ}

theorem GlobalTheory.ProjHol.rv_mul {x : Sp ℂ ⟶ PSpace ℂ N} {i j : Fin (N + 1)} (hi : InChart x i) (hj : InChart x j)
    (k : Fin (N + 1)) : rv x i j * rv x j k = rv x i k := by sorry
