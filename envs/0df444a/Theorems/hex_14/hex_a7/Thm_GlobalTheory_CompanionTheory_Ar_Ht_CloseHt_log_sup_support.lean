-- Prove2me | Theorems.hex_14.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Ht_CloseHt_log_sup_support
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.CloseHt.log_sup_support
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:03:16.668477+00:00
-- url     : https://prove2.me/theorems/14a716ea-e594-5188-9db3-936c2ab71236
-- title:
--   Close Ht: log sup support
-- statement:
--   The Close Ht construction uses the log sup support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootHeightDifferenceBound.lean#L16-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootHeightDifferenceBound.lean#L16-L44

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_7f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalBoundHeightCompareStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_3d.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.CloseHt
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Ht.CloseHt.log_sup_support {ι : Type} [Fintype ι] (x : ι → L) (hx : ∃ i, x i ≠ 0) :
    (Function.support fun v : FinitePlace L => Real.log (⨆ i, v (x i))).Finite := by sorry
