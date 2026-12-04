-- Prove2me | Theorems.hex_33.hex_27.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_continuous_scalC
-- name    : GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.continuous_scalC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:17:42.321593+00:00
-- url     : https://prove2.me/theorems/33270748-97f2-5bac-8fc1-b12d7532d966
-- title:
--   Hd: continuous scal C
-- statement:
--   The Hd construction uses the continuous scal C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ExistsSchwartzBruhatPiMajorant.lean#L141-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ExistsSchwartzBruhatPiMajorant.lean#L141-L145

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.continuous_scalC : Continuous (scalC : IdeleGroup k → GL ι 𝔸[k]) := by sorry
