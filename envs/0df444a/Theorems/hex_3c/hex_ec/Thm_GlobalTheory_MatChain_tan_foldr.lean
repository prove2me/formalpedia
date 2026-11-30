-- Prove2me | Theorems.hex_3c.hex_ec.Thm_GlobalTheory_MatChain_tan_foldr
-- name    : GlobalTheory.MatChain.tan_foldr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:12:05.01714+00:00
-- url     : https://prove2.me/theorems/3cec7519-5c20-5f4c-8757-aeb8afff5b52
-- title:
--   Mat Chain: tan foldr
-- statement:
--   The Mat Chain construction uses the tan foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L274-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantCoeffInvariantOperatorAlongMatrix.lean#L274-L291

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FoldPermutation
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MatChain
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open ReciprocityTheory.ChartRestriction.G.TB.PointMapComposition ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) (K : Type) [Field K] [Algebra ℚ K] [Algebra V K]

theorem GlobalTheory.MatChain.tan_foldr {n : ℕ} (j : Fin n) (v : Fin d → K) {Ix : Type} (x : Ix → Pt V n d) (w : Ix → Fin d → K)
    (hx : ∀ s i, MvPowerSeries.constantCoeff (x s i) = 0) (h : ∀ s, Tan (lawK K B) j v (mapPt K (x s)) (w s))
    (L : List Ix) :
    (∀ i, MvPowerSeries.constantCoeff ((L.map x).foldr (addV B.G.F) 0 i) = 0) ∧
      Tan (lawK K B) j v (mapPt K ((L.map x).foldr (addV B.G.F) 0)) (L.map w).sum := by sorry
