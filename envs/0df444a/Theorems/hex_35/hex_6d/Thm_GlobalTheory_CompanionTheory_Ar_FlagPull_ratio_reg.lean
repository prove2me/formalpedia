-- Prove2me | Theorems.hex_35.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_ratio_reg
-- name    : GlobalTheory.CompanionTheory.Ar.FlagPull.ratio_reg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:20:10.447657+00:00
-- url     : https://prove2.me/theorems/356da853-32a0-5da3-bab9-f67656cf82b3
-- title:
--   Flag Pull: ratio reg
-- statement:
--   The Flag Pull construction uses the ratio reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L195-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StalkSpecializesBijective.lean#L195-L221

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'} {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}

theorem GlobalTheory.CompanionTheory.Ar.FlagPull.ratio_reg {X' : Scheme.{0}} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} (hv : AI.I1.IsBlockMap κ v)
    (hy : ∀ q, y' (v q) = i (y q)) {p' : Cpt ξ'} {c' : ∀ k', J' k'}
    (hc : InChart ξ' (fun c'' : ∀ k', J' k' => ∏ k', y' ⟨k', c'' k'⟩) c' p') {d : ∀ k, J k}
    (hd : ∀ k, v ⟨k, d k⟩ = ⟨κ k, c' (κ k)⟩) :
    (∏ k, y ⟨k, d k⟩) ≠ 0 ∧ ∀ d' : ∀ k, J k, i ((∏ k, y ⟨k, d' k⟩) / ∏ k, y ⟨k, d k⟩) ∈ regAt ξ' p' := by sorry
