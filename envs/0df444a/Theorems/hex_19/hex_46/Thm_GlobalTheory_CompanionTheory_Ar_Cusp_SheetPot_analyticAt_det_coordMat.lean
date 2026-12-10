-- Prove2me | Theorems.hex_19.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SheetPot_analyticAt_det_coordMat
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.SheetPot.analyticAt_det_coordMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T11:29:49.989084+00:00
-- url     : https://prove2.me/theorems/1946dad0-baec-5286-9ebe-57b540dfe5fa
-- title:
--   Sheet Pot: analytic At det coord Mat
-- statement:
--   The Sheet Pot construction uses the analytic At det coord Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspVolumeLimit.lean#L122-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspVolumeLimit.lean#L122-L131

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_8f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionSystemWeightRightStatement
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBound
import Definitions.hex_55.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeFourth
import Definitions.hex_bb.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductAdjoint
import Definitions.hex_65.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrame
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_3a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartLocalNormalForm
import Definitions.hex_2c.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPshPhMu
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_3e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NormIteratedFDerivApplyLeOfHomogeneousPart
import Definitions.hex_c2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyIteratedFDerivEqZeroOfRealSubspace
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLimit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.SheetPot
open GlobalTheory.CompanionTheory.Ar.HodgeAdj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem GlobalTheory.CompanionTheory.Ar.Cusp.SheetPot.analyticAt_det_coordMat {n m : ℕ} {u : Fin m → (Fin n → ℂ) → Fin g → ℂ} {t : Fin n → ℂ}
    (L : Matrix (Fin m) (Fin g) ℂ) (hu : ∀ i, AnalyticAt ℂ (u i) t) :
    AnalyticAt ℂ (fun t' => (coordMat L fun i => u i t').det) t := by sorry
