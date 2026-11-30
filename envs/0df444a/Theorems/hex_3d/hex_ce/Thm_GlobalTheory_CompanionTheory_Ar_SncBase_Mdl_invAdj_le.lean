-- Prove2me | Theorems.hex_3d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_invAdj_le
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.invAdj_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:08:29.083733+00:00
-- url     : https://prove2.me/theorems/3dce9c6a-eeea-545c-9f6c-b11c945c5269
-- title:
--   Mdl: inv Adj le
-- statement:
--   The Mdl construction uses the inv Adj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitAtOfMulRight.lean#L198-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitAtOfMulRight.lean#L198-L207

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
variable [CharZero Ω]

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.invAdj_le {p : Cpt ξ} (hp : Char0 ξ p) {A : Subalgebra ℚ Ω} {h : Ω} (hA : ∀ s ∈ A, s ∈ regAt ξ p)
    (hh : unitAt ξ p h) {s : Ω} (hs : s ∈ invAdj A h) : s ∈ regAt ξ p := by sorry
