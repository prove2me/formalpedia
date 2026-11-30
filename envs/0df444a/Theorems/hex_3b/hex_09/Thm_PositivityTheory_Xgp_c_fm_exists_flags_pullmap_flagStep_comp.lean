-- Prove2me | Theorems.hex_3b.hex_09.Thm_PositivityTheory_Xgp_c_fm_exists_flags_pullmap_flagStep_comp
-- name    : PositivityTheory.Xgp.c_fm_exists_flags_pullmap.flagStep_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:57:25.588852+00:00
-- url     : https://prove2.me/theorems/3b09367c-47f9-58dc-9f3e-9b86d887341a
-- title:
--   c fm exists flags pullmap: flag Step comp
-- statement:
--   The c fm exists flags pullmap construction uses the flag Step comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsPullmap.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsPullmap.lean#L10-L13

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_3b.hex_7d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsPullmap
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_pullmap

theorem PositivityTheory.Xgp.c_fm_exists_flags_pullmap.flagStep_comp {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N]
    (T : M →ₗ[G] N) {r : ℕ} (b : Fin r → M) (i : ℕ) :
    flagStep G (fun k => T (b k)) i = (flagStep G b i).map T := by sorry
