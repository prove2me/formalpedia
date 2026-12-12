-- Prove2me | Theorems.hex_11.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Cmp_chg_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Cmp.chg_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:33:35.099084+00:00
-- url     : https://prove2.me/theorems/1196bfa2-e1d2-570c-91ff-2ed8899822ca
-- title:
--   Cmp: chg eq
-- statement:
--   The Cmp construction uses the chg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionAnalyticNorm.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionAnalyticNorm.lean#L35-L52

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_dd.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFramesAnalyticStatement
import Definitions.hex_15.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEigenLineGeneratorStatement
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionsFlatAgreeStatement
import Definitions.hex_43.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicChartNearPointStatement
import Definitions.hex_a4.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentOpenStalksDomainStatement
import Definitions.hex_41.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunctionStatement
import Definitions.hex_b1.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointValueHolomorphicStatement
import Definitions.hex_57.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionAnalyticNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Cmp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Flat.Cmp.chg_eq {U : Set (Xo.XF c)} {τ : E →+* ℂ} {σ : c.F →+* ℂ} {Φ : CFn Xo c} {φ : FrameFn Xo c}
    (hΦ : IsUnitAn τ σ Φ) (hφ : IsLineFn U τ φ) {y : Sp ℂ ⟶ Xo.XF c} {v v' : Vecs y D.p} {w w' : Vecs y D.q}
    (h : IsFramed U τ σ y v w) (h' : IsFramed U τ σ y v' w') {κ : ℂ} (e : φ ℂ y v w = κ * Φ y v w) :
    φ ℂ y v' w' = κ * Φ y v' w' := by sorry
