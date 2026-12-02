-- Prove2me | solution 1 for UnitaryProducts.Paper.exactGap_pos_gb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:12.772085+00:00
-- url     : https://prove2.me/submissions/34bdce20-76cf-4b5b-849c-cf25317ee087

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap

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
theorem _root_.solution (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (m : ℕ) (B : ℝ → Set ℝ) (hband : (band F hF m B).1)
    (hout : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∃ i, (hF s hs).eigenvalues i ∉ B s) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 < exactGap F hF B s := by
  intro s hs
  have h0 := hband.1
  rw [← hband.2.1 s hs] at h0
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h0
  obtain ⟨j, hj⟩ := hout s hs
  classical
  unfold exactGap UnitaryProducts.finiteSpectralDistance
  rw [dif_pos hs]
  split
  · rw [Finset.lt_inf'_iff]
    intro k hk
    rw [Finset.lt_inf'_iff]
    intro l hl
    exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦
      (Finset.mem_filter.mp hl).2 (h ▸ (Finset.mem_filter.mp hk).2))
  · next h =>
    exact (h ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩,
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩).elim
end UnitaryProducts.Paper
