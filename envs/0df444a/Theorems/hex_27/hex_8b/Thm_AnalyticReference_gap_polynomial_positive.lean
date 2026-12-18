-- Prove2me | Theorems.hex_27.hex_8b.Thm_AnalyticReference_gap_polynomial_positive
-- name    : AnalyticReference.gap_polynomial_positive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:51:50.003826+00:00
-- url     : https://prove2.me/theorems/278b72a3-a0e8-5a26-bef2-f8c182319264
-- title:
--   Analytic Reference: gap polynomial positive
-- statement:
--   The Analytic Reference construction uses the gap polynomial positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/GapPolynomialPositive.lean#L54-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/GapPolynomialPositive.lean#L54-L78

import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformisedDegreePolynomialAntisymmetricStatement
import Definitions.hex_00.hex_0f.Def_Development_WeilBound_CoreStatements_FlagImmersions_HasPerConj
import Definitions.hex_06.hex_78.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsModelOfEq
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
import Definitions.hex_2b.hex_58.Def_Development_WeilBound_CoreStatements_FlagImmersions_PerCoord
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Definitions.hex_0c.hex_42.Def_Development_WeilBound_CoreStatements_FlagImmersions_RankLem
import Definitions.hex_62.hex_95.Def_Development_WeilBound_CoreStatements_FlagImmersions_EqZeroOfTri
import Definitions.hex_c1.hex_ed.Def_Development_WeilBound_CoreStatements_FlagImmersions_GenRigidOf
import Definitions.hex_9e.hex_82.Def_Development_WeilBound_CoreStatements_FlagImmersions_CountableBall
import Definitions.hex_bf.hex_e1.Def_Development_WeilBound_CoreStatements_FlagImmersions_Imports
import Definitions.hex_62.hex_32.Def_Development_WeilBound_CoreStatements_CentralCharts_FlagImmersion
import Definitions.hex_68.hex_4f.Def_Development_WeilBound_CoreStatements_CentralCharts_GapPolynomialPositive
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExRefEff

theorem AnalyticReference.gap_polynomial_positive : Top.Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (Xo : ∀ l : Tor.Level H, Moduli D l) (l : Tor.Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)), Top.IsGlobal Xo l c Y → 1 ≤ D.p → 1 ≤ D.q → ∀ (G : RefGeo Y) (A : G.An) (ν : RootIx D → ℤ), (∀ τ (i k : Fin (D.p + D.q)), i < k → ν (τ, k) < ν (τ, i)) → 0 < MvPolynomial.eval (fun a => (gapN ν a : ℝ)) A.Sys.degPoly := by sorry
