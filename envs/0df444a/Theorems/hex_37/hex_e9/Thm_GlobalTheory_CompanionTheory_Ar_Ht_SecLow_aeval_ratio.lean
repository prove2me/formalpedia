-- Prove2me | Theorems.hex_37.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_aeval_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.SecLow.aeval_ratio
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:40:41.733068+00:00
-- url     : https://prove2.me/theorems/37e957ef-7bdc-5402-bafc-f0724bb7cf0c
-- title:
--   Sec Low: aeval ratio
-- statement:
--   The Sec Low construction uses the aeval ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean#L38-L41

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Ht.SecLow.aeval_ratio {F : Type} [Field F] (v : (Σ k, ι k) → F) (c : ∀ k, ι k) {G : MRing ι} {d : K → ℕ}
    (hG : IsMultiHomog G d) :
    aeval (fun p : Σ k, ι k => v p / v ⟨p.1, c p.1⟩) G = aeval v G * ∏ k, (v ⟨k, c k⟩)⁻¹ ^ d k := by sorry
