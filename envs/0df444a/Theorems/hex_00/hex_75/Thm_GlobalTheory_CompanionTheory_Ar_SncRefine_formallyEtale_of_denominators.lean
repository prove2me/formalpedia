-- Prove2me | Theorems.hex_00.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_formallyEtale_of_denominators
-- name    : GlobalTheory.CompanionTheory.Ar.SncRefine.formallyEtale_of_denominators
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:10:03.005146+00:00
-- url     : https://prove2.me/theorems/0075ec01-a4ac-5840-bcc1-940f2c4b984d
-- title:
--   Snc Refine: formally Etale of denominators
-- statement:
--   The Snc Refine construction uses the formally Etale of denominators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelReindexedCoords.lean#L52-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelReindexedCoords.lean#L52-L67

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncRefine

theorem GlobalTheory.CompanionTheory.Ar.SncRefine.formallyEtale_of_denominators {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.FiniteType A B] (hinj : Function.Injective (algebraMap A B))
    (hden : ∀ (q : Ideal B), q.IsPrime → ∀ t : B,
      ∃ u v : A, algebraMap A B u ∉ q ∧ algebraMap A B v = algebraMap A B u * t) :
    Algebra.FormallyEtale A B := by sorry
