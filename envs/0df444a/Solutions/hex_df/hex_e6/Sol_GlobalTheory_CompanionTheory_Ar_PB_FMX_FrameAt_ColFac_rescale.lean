-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.ColFac.rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:56.088811+00:00
-- url     : https://prove2.me/submissions/6827b01d-8b41-472e-8854-6c97738348c6

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
namespace ColFac
theorem _root_.solution {Ω : Type} [Field Ω] {R : Subring Ω} {a b : ℕ} {M : Matrix (Fin a) (Fin b) Ω} {X c v : Ω}
    (hc : c ≠ 0) (hv : v ≠ 0) (hvR : v ∈ R) (hvi : v⁻¹ ∈ R) (h : ColFac R ((c * v) • M) (c * X)) : ColFac R M X := by
  obtain ⟨U, U', hU, hU', hUU, e⟩ := h
  refine ⟨v⁻¹ • U, v • U', fun i j => R.mul_mem hvi (hU i j), fun i j => R.mul_mem hvR (hU' i j), ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv, one_smul, hUU]
  · have h0 : c * v ≠ 0 := mul_ne_zero hc hv
    have : M = (c * v)⁻¹ • ((c * X) • U) := by rw [← e, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [this, smul_smul, smul_smul]
    congr 1
    field_simp
end ColFac
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
