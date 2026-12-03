-- Prove2me | Theorems.hex_0c.hex_dd.Thm_GlobalTheory_Adelic_LinSys_mem_chartAt
-- name    : GlobalTheory.Adelic.LinSys.mem_chartAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:57.295738+00:00
-- url     : https://prove2.me/theorems/0cdd8e90-1fdc-590b-a024-fc1e5656bbf4
-- title:
--   Lin Sys: mem chart At
-- statement:
--   The Lin Sys construction uses the mem chart At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSubPtsCutBaseChangeIff.lean#L104-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MemSubPtsCutBaseChangeIff.lean#L104-L104

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_42.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqSecHomSecToPow
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal)
open GlobalTheory.Adelic.LinSys
variable {k : Type} [Field k] (S : LinSys k)

theorem GlobalTheory.Adelic.LinSys.mem_chartAt (y : S.Y) : y ∈ S.L.U (S.chartAt y) := by sorry
