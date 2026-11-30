-- Prove2me | Theorems.hex_13.hex_4d.Thm_P2M_GlobalTheory_T_exists_isKerProj__948616fa31d0
-- name    : P2M_GlobalTheory_T_exists_isKerProj__948616fa31d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:31:39.831136+00:00
-- url     : https://prove2.me/theorems/134d211a-49f2-54a7-990f-097b7b88b21d
-- title:
--   P2 M Global Theory T exists is Ker Proj  948616fa31d0: P2 M Global Theory T exists is Ker Proj  948616fa31d0
-- statement:
--   The P2 M Global Theory T exists is Ker Proj  948616fa31d0 construction uses the P2 M Global Theory T exists is Ker Proj  948616fa31d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsIsKerProjStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsIsKerProjStatement.lean#L14-L15

import Mathlib
import Definitions.hex_e4.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsKerProj
import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_b1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsKerProjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_isKerProj__948616fa31d0 : ∀ (g : ℕ) (S : Matrix (Fin g) (Fin g) ℤ), ∃ Pr : Matrix (Fin g) (Fin g) ℝ, IsKerProj S Pr := by sorry

alias «GlobalTheory».«T».«exists_isKerProj'» := P2M_GlobalTheory_T_exists_isKerProj__948616fa31d0
