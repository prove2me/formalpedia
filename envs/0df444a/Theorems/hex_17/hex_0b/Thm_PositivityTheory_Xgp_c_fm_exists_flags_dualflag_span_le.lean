-- Prove2me | Theorems.hex_17.hex_0b.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_span_le
-- name    : PositivityTheory.Xgp.c_fm_exists_flags_dualflag.span_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:19.689216+00:00
-- url     : https://prove2.me/theorems/170bf23a-64ed-50f7-a377-e80683149167
-- title:
--   c fm exists flags dualflag: span le
-- statement:
--   The c fm exists flags dualflag construction uses the span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsDualflag.lean#L126-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsDualflag.lean#L126-L152

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_dualflag
variable {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N] {r : ℕ}

theorem PositivityTheory.Xgp.c_fm_exists_flags_dualflag.span_le {c : Fin r → M} (hc : LinearIndependent G c) (w : Fin r → N) (R : Subring G)
    {F u : Matrix (Fin r) (Fin r) G} (hF : IsUnit F.det) (hu : IsUnit u.det)
    (h : Submodule.span R (Set.range (colFrame c u)) = Submodule.span R (Set.range (colFrame c F))) :
    Submodule.span R (Set.range (colFrame w Fᵀ⁻¹)) ≤ Submodule.span R (Set.range (colFrame w uᵀ⁻¹)) := by sorry
