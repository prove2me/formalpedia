-- Prove2me | Theorems.hex_21.hex_a5.Thm_RootFieldNumerics_Ref_prod_pullDeg
-- name    : RootFieldNumerics.Ref.prod_pullDeg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:16:58.921762+00:00
-- url     : https://prove2.me/theorems/21a590ab-d017-5b4b-be83-5b93f930ffe2
-- title:
--   Ref: prod pull Deg
-- statement:
--   The Ref construction uses the prod pull Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L94-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L94-L105

import Mathlib
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphicStatement
import Definitions.hex_3c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_SamePotTransRsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm blockFnField)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {ι₀ : K₀ → Type} {ι : K → Type} [∀ k, Fintype (ι₀ k)]
  [∀ k, Fintype (ι k)] {κ : K₀ → K} {v : (Σ k, ι₀ k) → Σ k, ι k} {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]

theorem RootFieldNumerics.Ref.prod_pullDeg (hκ : Function.Injective κ) (w : K → Ω) (a : K₀ → ℤ) :
    ∏ k, w k ^ pullDeg κ a k = ∏ k, w (κ k) ^ a k := by sorry
