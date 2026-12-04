-- Prove2me | Theorems.hex_29.hex_d4.Thm_GlobalTheory_ProjHol_eventually_inChart
-- name    : GlobalTheory.ProjHol.eventually_inChart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:49:42.451193+00:00
-- url     : https://prove2.me/theorems/29d46991-aa58-5543-97db-7b05a6093d4c
-- title:
--   Proj Hol: eventually in Chart
-- statement:
--   The Proj Hol construction uses the eventually in Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNhdsNEInChart.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyNhdsNEInChart.lean#L67-L69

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
variable {φ ψ : ℂ → (Sp ℂ ⟶ PSpace ℂ N)}

theorem GlobalTheory.ProjHol.eventually_inChart (hφ : IsHolTo (Set.univ : Set ℂ) φ) {z : ℂ} {i : Fin (N + 1)} (h : InChart (φ z) i) :
    ∀ᶠ w in 𝓝 z, InChart (φ w) i := by sorry
