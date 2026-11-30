-- Prove2me | Theorems.hex_41.hex_8b.Thm_GlobalTheory_PeriodLift_perLev_of_periods
-- name    : GlobalTheory.PeriodLift.perLev_of_periods
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:24.051075+00:00
-- url     : https://prove2.me/theorems/418b1b90-4f8b-519b-bbab-3c6fa6d4b9f3
-- title:
--   Period Lift: per Lev of periods
-- statement:
--   The Period Lift construction uses the per Lev of periods property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsLocalPeriodMatrix.lean#L49-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsLocalPeriodMatrix.lean#L49-L96

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_0b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelForm
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLocalPeriodMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PeriodLift
open GlobalTheory.LocLift GlobalTheory.ThetaValueCont Filter Topology

theorem GlobalTheory.PeriodLift.perLev_of_periods (hT : ThetaUnifAV) (hmul : Out.MulNSt) (P : Out.PolAV (Sp ℂ)) {g : ℕ} (hg : P.g = g) (k : ℕ)
    (e : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ P.A)) (hadd : ∀ z w, e (z + w) = e z * e w)
    (hon : Function.Surjective e) (hol : IsHolTo Set.univ fun z => (e z).left)
    (p : (Fin g ⊕ Fin g → ℤ) →+ (Fin g → ℂ)) (hker : ∀ z, e z = 1 ↔ z ∈ p.range) (hi : Function.Injective p)
    (hs : Submodule.span ℝ (Set.range p) = ⊤) (hd : DiscreteTopology p.range)
    (hweil : ∀ (n : ℕ) (a b : Fin g ⊕ Fin g → ℤ) (c : ℂˣ), 0 < n →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (omegaStd a b : ℂ) / n) →
      Out.WeilIs P.A P.L n (e ((n : ℂ)⁻¹ • p a)) (e ((n : ℂ)⁻¹ • p b)) (unitOn c)) :
    IsUnit (Matrix.of fun i j => p (Pi.single (.inr j) 1) i).det ∧
      PerLev P ((Matrix.of fun i j => p (Pi.single (.inr j) 1) i)⁻¹ * Matrix.of fun i j => p (Pi.single (.inl j) 1) i) k
        fun a => e ((k : ℂ)⁻¹ • p a) := by sorry
