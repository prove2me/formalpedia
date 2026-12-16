-- Prove2me | Theorems.hex_3d.hex_1d.Thm_LevelTowerAlt_integral_point_extends_compact
-- name    : LevelTowerAlt.integral_point_extends_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T15:44:20.22249+00:00
-- url     : https://prove2.me/theorems/3d1d9664-a5e4-5840-8848-a8e416a2cf84
-- title:
--   Level Tower Alt: integral point extends compact
-- statement:
--   The Level Tower Alt construction uses the integral point extends compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IntegralPointExtendsCompact.lean#L28-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/IntegralPointExtendsCompact.lean#L28-L92

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_b4.hex_0d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TorusModelCochar
import Definitions.hex_9f.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieMetricStatement
import Definitions.hex_da.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NumberFieldPointIntegralModelStatement
import Definitions.hex_fc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalHermitianFibreStatement
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbelianPartExtensionStatement
import Definitions.hex_73.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHeightBoundStatement
import Definitions.hex_ef.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLieSignatureStatement
import Definitions.hex_39.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieSignatureNumberFieldStatement
import Definitions.hex_2a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBoundStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_31.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesOfFrame
import Definitions.hex_62.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbedding
import Definitions.hex_2c.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbelianPartHeightLinear
import Definitions.hex_01.hex_59.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IntegralPointExtendsCompact
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open LevelTowerAlt

theorem LevelTowerAlt.integral_point_extends_compact : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Tor.Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (L₀ : Type) [Field L₀] [NumberField L₀], 1 ≤ D.p + D.q → ∀ w ∈ Small.ptsOver L₀ (mCoordIdeal y), ∃ (L : Type) (_ : Field L) (_ : NumberField L) (e : L₀ →+* L) (z : Sp (𝓞 L) ⟶ 𝔐.X) (P : AbPart 𝔐.t (spMap (algebraMap (𝓞 L) L) ≫ z)) (V : Type) (_ : AddCommGroup V) (_ : Module L V) (_ : Module (𝓞 L) V) (_ : IsScalarTower (𝓞 L) L V) (MV : LieModel P.tK.G (𝟙 (Sp L)) V) (A : LinPt E L (CMType H) V), CoordsAt 𝔐.ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) (fun p => e (w p)) ∧ 𝔐.IsLinPtOf z P MV A ∧ (∀ s, Module.finrank L (eigSp A.ρ (A.σ s)) = labelRk D s) ∧ Module.finrank (𝓞 L) A.Bq.carrier ≤ Fintype.card (CMType H) * (D.p + D.q) := by sorry
