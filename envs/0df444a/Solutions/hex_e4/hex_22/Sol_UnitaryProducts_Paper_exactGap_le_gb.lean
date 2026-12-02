-- Prove2me | solution 1 for UnitaryProducts.Paper.exactGap_le_gb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:01.786152+00:00
-- url     : https://prove2.me/submissions/d0c90a37-dc5b-4a44-a374-118ed511cb7d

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
    (B : ℝ → Set ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {i j : Fin d}
    (hi : (hF s hs).eigenvalues i ∈ B s) (hj : (hF s hs).eigenvalues j ∉ B s) :
    exactGap F hF B s ≤ |(hF s hs).eigenvalues i-(hF s hs).eigenvalues j| := by
  classical
  unfold exactGap UnitaryProducts.finiteSpectralDistance
  rw [dif_pos hs]
  split
  · refine (Finset.inf'_le _ (b := i) ?_).trans (Finset.inf'_le
      (fun l ↦ |(hF s hs).eigenvalues i-(hF s hs).eigenvalues l|) (b := j) ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  · next h =>
    exact (h ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩).elim
end UnitaryProducts.Paper
