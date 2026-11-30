-- Prove2me | Theorems.hex_35.hex_47.Thm_PositivityTheory_Xgn_RealisationRoots_telescope_add
-- name    : PositivityTheory.Xgn.RealisationRoots.telescope_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:57:32.705846+00:00
-- url     : https://prove2.me/theorems/354727c8-a0b5-5dae-9560-3c58780b73e9
-- title:
--   Realisation Roots: telescope add
-- statement:
--   The Realisation Roots construction uses the telescope add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L196-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L196-L210

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4a.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RootOfRealisationTelescoping
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.RealisationRoots
open ReciprocityTheory.AnForm.M

theorem PositivityTheory.Xgn.RealisationRoots.telescope_add {G : Type} [AddCommMonoid G] {N : ℕ} (x y : Fin N → G)
    (h : ∀ i : Fin N, x i + y i = if h : 0 < (i : ℕ) then y ⟨i - 1, by omega⟩ else 0)
    (i₀ : Fin N) (hi : (i₀ : ℕ) + 1 = N) : (∑ i, x i) + y i₀ = 0 := by sorry
