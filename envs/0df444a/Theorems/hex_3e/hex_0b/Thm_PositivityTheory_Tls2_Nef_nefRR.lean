-- Prove2me | Theorems.hex_3e.hex_0b.Thm_PositivityTheory_Tls2_Nef_nefRR
-- name    : PositivityTheory.Tls2.Nef.nefRR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:28:29.615646+00:00
-- url     : https://prove2.me/theorems/3e0b786e-02cf-51e2-b28e-b4cd4f757437
-- title:
--   Nef: nef RR
-- statement:
--   The Nef construction uses the nef RR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/NefDivisors/NefRR.lean#L14-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/NefDivisors/NefRR.lean#L14-L52

import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Definitions.hex_12.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeLeSpanNormStatement
import Definitions.hex_b5.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShiftStatement
import Definitions.hex_63.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLatticeStatement
import Definitions.hex_dc.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankLeAddOfMem
import Definitions.hex_f4.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpperStatement
import Definitions.hex_a2.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoOfAsymptoticBoundsStatement
import Definitions.hex_e4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionsAsymptotic
import Definitions.hex_72.hex_eb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_NefDivisors_NefRR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Nef
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology

theorem PositivityTheory.Tls2.Nef.nefRR : GlobalTheory.CompanionTheory.Ar.Pub.NefRR := by sorry
