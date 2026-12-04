-- Prove2me | Theorems.hex_17.hex_a4.Thm_RootFieldNumerics_Ref_birational_of_block
-- name    : RootFieldNumerics.Ref.birational_of_block
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:16:37.712329+00:00
-- url     : https://prove2.me/theorems/17a46653-9037-51a1-ad3b-49f1382e2d30
-- title:
--   Ref: birational of block
-- statement:
--   The Ref construction uses the birational of block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/SamePotTransRsmul.lean#L38-L47

import Mathlib
import Definitions.hex_a4.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionPotentialPullback
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_ad.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyReindexed
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphicStatement
import Definitions.hex_3c.hex_3e.Def_Development_WeilBound_CoreStatements_FlagImmersions_SamePotTransRsmul
import Theorems.hex_74.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_BlockImage_birational_of_block_ab8106bdde24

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

theorem RootFieldNumerics.Ref.birational_of_block {y₀ : (Σ k, ι₀ k) → Ω} {y : (Σ k, ι k) → Ω} (hv : IsBlockMap κ v)
    (hy : ∀ p, y (v p) = y₀ p) (hB : Birational y₀) : Birational y := by sorry
