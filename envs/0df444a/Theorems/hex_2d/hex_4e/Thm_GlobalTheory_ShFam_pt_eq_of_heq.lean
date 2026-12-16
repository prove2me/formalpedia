-- Prove2me | Theorems.hex_2d.hex_4e.Thm_GlobalTheory_ShFam_pt_eq_of_heq
-- name    : GlobalTheory.ShFam.pt_eq_of_heq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:08:17.884499+00:00
-- url     : https://prove2.me/theorems/2d4e2886-0d62-5e31-81b1-e6db32354453
-- title:
--   Sh Fam: pt eq of heq
-- statement:
--   The Sh Fam construction uses the pt eq of heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PeriodComparisonProvisional.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PeriodComparisonProvisional.lean#L30-L32

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PeriodComparisonProvisional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.ShFam
variable {D : D7}

theorem GlobalTheory.ShFam.pt_eq_of_heq {r j p r' j' : ℕ} {Λ : ModuliIntegralCharts.Loc D r j p} {Λ' : ModuliIntegralCharts.Loc D r' j' p} (hr : r = r') (hj : j = j')
    (hΛ : HEq Λ Λ') : Λ.Pt Λ.YY = Λ'.Pt Λ'.YY := by sorry
