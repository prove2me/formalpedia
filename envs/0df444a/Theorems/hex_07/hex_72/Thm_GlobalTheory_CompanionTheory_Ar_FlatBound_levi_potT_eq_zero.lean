-- Prove2me | Theorems.hex_07.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_levi_potT_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.FlatBound.levi_potT_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:14:22.577571+00:00
-- url     : https://prove2.me/theorems/07720ea2-49e2-4a66-9a3d-7833cef7c858
-- title:
--   Flat Bound: levi pot T eq zero
-- statement:
--   The Flat Bound construction uses the levi pot T eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PotentialBoundedPshBoth.lean#L140-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PotentialBoundedPshBoth.lean#L140-L166

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound
variable {e : ℕ} {σ : Type} (S : PB.AnSys e σ) (a : σ)

theorem GlobalTheory.CompanionTheory.Ar.FlatBound.levi_potT_eq_zero (h : ∀ t, IsPsh S.A ((S.potT a t).rsmul (-1)) ∧ IsPsh S.A (S.potT a t))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ S.t₀) (j : Fin S.A.n) {y : Fin e → ℂ}
    (hy : y ∈ (S.A.chart j).target) (w : Fin e → ℂ) :
    ContDiffAt ℝ 2 ((S.potT a t).φ ((S.A.chart j).symm y) ∘ (S.A.chart j).symm) y ∧
      levi ((S.potT a t).φ ((S.A.chart j).symm y) ∘ (S.A.chart j).symm) y w = 0 := by sorry
