-- Prove2me | Theorems.hex_0b.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Reg_isClosed_of_maximal
-- name    : GlobalTheory.CompanionTheory.Ar.Sl.Reg.isClosed_of_maximal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:54:29.044921+00:00
-- url     : https://prove2.me/theorems/0bced2c6-ba2b-5ef6-9a27-7c5cd6787334
-- title:
--   Reg: is Closed of maximal
-- statement:
--   The Reg construction uses the is Closed of maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionDivisibleByDenominator.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SectionDivisibleByDenominator.lean#L32-L42

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_91.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIdealExtensionLocalDomainStatement
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GroupSchemeIntegralNoetherianStatement
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleSectionDivisibleStatement
import Definitions.hex_b8.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointValuationRingLiftStatement
import Definitions.hex_87.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicPointOverNumberFieldStatement
import Definitions.hex_14.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionPointLineBundleUnitStatement
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_55.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionDivisibleByDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Reg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.Ar.Sl.Reg.isClosed_of_maximal (G : Over (Sp (𝓞 L))) [LocallyOfFiniteType G.hom] {W : G.left.Opens} (hW : IsAffineOpen W)
    (m : Ideal Γ(G.left, W)) [hm : m.IsMaximal] :
    IsClosed ({hW.fromSpec (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(G.left, W))} : Set G.left) := by sorry
