-- Prove2me | Theorems.hex_33.hex_d2.Thm_GlobalTheory_ShortUnits_valuation_nat
-- name    : GlobalTheory.ShortUnits.valuation_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:54:40.208455+00:00
-- url     : https://prove2.me/theorems/33d26bcd-bbfd-50b9-9153-0d809ef1e1b8
-- title:
--   Short Units: valuation nat
-- statement:
--   The Short Units construction uses the valuation nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/NotMemOfCoprime.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/NotMemOfCoprime.lean#L20-L22

import Mathlib
import Definitions.hex_e4.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortValDesc
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_44.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EqZeroOfComplex
import Definitions.hex_f2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardFunLevQ
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_9a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsIntegralZpowOfPowEqOne
import Definitions.hex_8b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NotMemOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShortUnits
open GlobalTheory.LatticeIndex GlobalTheory.TrivLattice
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))

theorem GlobalTheory.ShortUnits.valuation_nat {k : ℕ} (hk : (k : 𝓞 K) ∉ la.asIdeal) : la.valuation K (k : K) = 1 := by sorry
