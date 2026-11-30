-- Prove2me | Theorems.hex_46.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_zpow_factor
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.zpow_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:46:29.073992+00:00
-- url     : https://prove2.me/theorems/4674e83a-6347-4c72-8a2a-acb8d3963c2c
-- title:
--   Unit Chart: zpow factor
-- statement:
--   The Unit Chart construction uses the zpow factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L205-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemOfAevalEqZero.lean#L205-L211

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.UnitChart.zpow_factor {a b : K → ℕ} (Y : K → Ω) (hY : ∀ k, Y k ≠ 0) :
    (∏ k, Y k ^ (-((a k : ℤ) - b k))) * ∏ k, Y k ^ a k = ∏ k, Y k ^ b k := by sorry
