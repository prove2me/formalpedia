-- Prove2me | solution 1 for UnitaryProducts.Paper.trackedCircularBand_circularGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:22.963228+00:00
-- url     : https://prove2.me/submissions/8919e872-e56e-4e7d-b6b5-7e73dc2ead88

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Theorems.hex_14.hex_23.Thm_UnitaryProducts_Paper_circularGap_le_gb

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (W : ℝ → 𝕄) (α β : ℝ → ℝ) (hW : circularBand W α β)
    (hcont : ContinuousOn (fun s ↦ circularGap (W s) (α s) (β s)) (Icc 0 1))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < circularGap (W s) (α s) (β s)) :
    trackedCircularBand W α β (fun s ↦ circularGap (W s) (α s) (β s)) := by
  obtain ⟨ha, hb, h⟩ := hW
  exact ⟨ha, hb, hcont, fun s hs ↦ ⟨hpos s hs, (h s hs).1, (h s hs).2.1, (h s hs).2.2.1,
    (h s hs).2.2.2.1, (h s hs).2.2.2.2.1, (h s hs).2.2.2.2.2,
    fun _ _ hx hy hxs hys ↦ circularGap_le_gb hx hy hxs hys⟩⟩
end UnitaryProducts.Paper
