-- Prove2me | Theorems.hex_13.hex_38.Thm_PositivityTheory_Xgp_c_bm_exists_hom_isValueAt_zpow
-- name    : PositivityTheory.Xgp.c_bm_exists_hom.isValueAt_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:09:47.262604+00:00
-- url     : https://prove2.me/theorems/13383519-0456-50b7-b709-3b8c12e38245
-- title:
--   c bm exists hom: is Value At zpow
-- statement:
--   The c bm exists hom construction uses the is Value At zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsValueAtZpow.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsValueAtZpow.lean#L17-L22

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}

theorem PositivityTheory.Xgp.c_bm_exists_hom.isValueAt_zpow (hw : w ∈ mcPts (mCoordIdeal x)) {s : Ω} {v : ℂ} (h : IsValueAt x s w v) (hv : v ≠ 0)
    (n : ℤ) : IsValueAt x (s ^ n) w (v ^ n) := by sorry
