-- Prove2me | Theorems.hex_1e.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Kill_expand_injective__3531bc1fbaa3
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Kill_expand_injective__3531bc1fbaa3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:38.701544+00:00
-- url     : https://prove2.me/theorems/1e11740e-0e9d-50d3-b329-4ecce8db92e0
-- title:
--   P2 M Global Theory Companion Theory Ar Kill expand injective  3531bc1fbaa3: P2 M Global Theory Companion Theory Ar Kill expand injective  3531bc1fbaa3
-- statement:
--   The P2 M Global Theory Companion Theory Ar Kill expand injective  3531bc1fbaa3 construction uses the P2 M Global Theory Companion Theory Ar Kill expand injective  3531bc1fbaa3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaKernelDerivativeVanishes.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AlphaKernelDerivativeVanishes.lean#L61-L65

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Kill_expand_injective__3531bc1fbaa3 {n p : ℕ} (hp : p ≠ 0) :
    Function.Injective (expand p hp : PS R n d → PS R n d) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Kill».«expand_injective'» := P2M_GlobalTheory_CompanionTheory_Ar_Kill_expand_injective__3531bc1fbaa3
