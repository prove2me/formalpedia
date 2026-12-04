-- Prove2me | Theorems.hex_1f.hex_ac.Thm_GlobalTheory_ProjHol_rv_eq
-- name    : GlobalTheory.ProjHol.rv_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:26:30.588609+00:00
-- url     : https://prove2.me/theorems/1fac3705-13ee-55f1-b2e3-4749b69deeff
-- title:
--   Proj Hol: rv eq
-- statement:
--   The Proj Hol construction uses the rv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNhdsNEInChart.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNhdsNEInChart.lean#L19-L22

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

theorem GlobalTheory.ProjHol.rv_eq {x : Sp ℂ ⟶ PSpace ℂ N} {i : Fin (N + 1)} (h : InChart x i) (j : Fin (N + 1)) :
    rv x i j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (pullRatio x ⊤ i h j) := by sorry
