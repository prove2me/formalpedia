-- Prove2me | Theorems.hex_17.hex_ae.Thm_GlobalTheory_FormalTorsion_fhSt
-- name    : GlobalTheory.FormalTorsion.fhSt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:55:39.454098+00:00
-- url     : https://prove2.me/theorems/17ae00f2-f7af-5222-b286-8f7dbd0397bd
-- title:
--   Formal Torsion: fh St
-- statement:
--   The Formal Torsion construction uses the fh St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/MapPderiv.lean#L53-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/MapPderiv.lean#L53-L134

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_TwoChartSt
import Definitions.hex_af.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NonemptyTensorQuotientEquiv
import Definitions.hex_24.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsAdicCompleteOfFgOfNatCastMem
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AlgHomDualNumberExt
import Definitions.hex_23.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MapMaximalIdealEqKerMapResidue
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_DetJacobianFormalMulNEqPowMulUnitStatement
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesMemMapCOfCoeffMem
import Definitions.hex_a6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MulFConstAndMap
import Definitions.hex_dd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsReducedGenericFibreOfIsReduced
import Definitions.hex_e2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLawChartFiniteHeightSpecialFibreStatement
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FinEtaleFormallyUnramified
import Definitions.hex_4a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MapPderiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalTorsion

theorem GlobalTheory.FormalTorsion.fhSt : ∀ (p : ℕ) [Fact p.Prime], FHSt p := by sorry
