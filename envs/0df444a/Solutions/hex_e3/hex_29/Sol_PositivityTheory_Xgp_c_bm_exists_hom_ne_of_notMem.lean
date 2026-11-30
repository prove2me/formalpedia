-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.ne_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:47:47.816643+00:00
-- url     : https://prove2.me/submissions/4e28c1bd-e725-4669-9530-4e1a1fb84a3d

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
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution {q : Σ k, ι k} (h : (X q : MRing ι) ∉ mCoordIdeal w) : w q ≠ 0 := fun h0 => h (by
  show mConeMap w (X q) = 0
  rw [mConeMap, aeval_X, h0, map_zero, zero_mul])
end PositivityTheory.Xgp.c_bm_exists_hom
