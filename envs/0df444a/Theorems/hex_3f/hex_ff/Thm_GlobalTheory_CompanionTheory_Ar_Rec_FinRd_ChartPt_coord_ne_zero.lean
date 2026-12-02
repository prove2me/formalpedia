-- Prove2me | Theorems.hex_3f.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_ChartPt_coord_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.FinRd.ChartPt.coord_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:09:01.999343+00:00
-- url     : https://prove2.me/theorems/3fff9b54-0b19-507b-9737-355d53a03b0d
-- title:
--   Chart Pt: coord ne zero
-- statement:
--   The Chart Pt construction uses the coord ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartLatticeSpecializationValue.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartLatticeSpecializationValue.lean#L138-L143

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_4e.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeSpecializationValue
import Theorems.hex_09.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_TraceNormBounds_coord_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.ChartPt
open MvPolynomial
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {𝕜 : Type} [Field 𝕜] {z : (Σ k, ι k) → 𝕜}

theorem GlobalTheory.CompanionTheory.Ar.Rec.FinRd.ChartPt.coord_ne_zero (hz : z ∈ Small.ptsOver 𝕜 (mCoordIdeal y)) (p : Σ k, ι k) (h : z p ≠ 0) : y p ≠ 0 := by sorry
