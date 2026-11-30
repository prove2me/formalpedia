-- Prove2me | Theorems.hex_2f.hex_60.Thm_PositivityTheory_Xgp_c_fm_exists_flags_chgbasis_Mn_mul
-- name    : PositivityTheory.Xgp.c_fm_exists_flags_chgbasis.Mn.mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:15:51.233305+00:00
-- url     : https://prove2.me/theorems/2f607b77-77ab-44a1-b00f-dcce4794271c
-- title:
--   Mn: mul
-- statement:
--   The Mn construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsChgbasis.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFmExistsFlagsChgbasis.lean#L30-L47

import Mathlib
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_a0.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AdjoinLow
import Definitions.hex_0f.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsChgbasis
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul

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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_chgbasis
variable {N : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem PositivityTheory.Xgp.c_fm_exists_flags_chgbasis.Mn.mul [IsDomain R] {M B : Matrix (Fin N) (Fin N) R} (h : Mn M) (hB : B.BlockTriangular id)
    (hd : B.det ≠ 0) : Mn (M * B) := by sorry
