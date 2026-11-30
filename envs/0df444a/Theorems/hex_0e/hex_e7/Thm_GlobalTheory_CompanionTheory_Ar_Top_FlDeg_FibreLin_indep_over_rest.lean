-- Prove2me | Theorems.hex_0e.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_FibreLin_indep_over_rest
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_over_rest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:13:52.319482+00:00
-- url     : https://prove2.me/theorems/0ee7ecac-1089-4bb4-ae26-f5410503d317
-- title:
--   Fibre Lin: indep over rest
-- statement:
--   The Fibre Lin construction uses the indep over rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/GenericFibreLinearEquations.lean#L102-L107

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_2c.hex_52.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsBlockMapDrop
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_AlgebraicIndependentLinearForms
import Definitions.hex_25.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenericFibreLinearEquations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Top.FlDeg

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.FibreLin.indep_over_rest {F E I C : Type} [Field F] [Field E] [Algebra F E] (e : I → E)
    (he : AlgebraicIndependent F e) (r : Option C → I) (hr : Function.Injective r) :
    AlgebraicIndependent (IntermediateField.adjoin F (e '' (Set.range r)ᶜ)) (e ∘ r) := by sorry
