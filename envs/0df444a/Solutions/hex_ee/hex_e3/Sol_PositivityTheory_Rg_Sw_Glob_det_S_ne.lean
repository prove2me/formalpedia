-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.det_S_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:54:17.854134+00:00
-- url     : https://prove2.me/submissions/057b0562-0ae9-4fd1-aae1-a47ebf450b97

import Definitions.hex_18.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobData
import Definitions.hex_c8.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SplitB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution {A B C Dm : Matrix (Fin n) (Fin n) ℂ} (h : A * Dmᴴ - B * Cᴴ = 1) :
    (C * Cᴴ + Dm * Dmᴴ).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have e : star v ⬝ᵥ ((C * Cᴴ + Dm * Dmᴴ) *ᵥ v) =
      star (Cᴴ *ᵥ v) ⬝ᵥ (Cᴴ *ᵥ v) + star (Dmᴴ *ᵥ v) ⬝ᵥ (Dmᴴ *ᵥ v) := by
    rw [star_mulVec, star_mulVec, conjTranspose_conjTranspose, conjTranspose_conjTranspose, ← dotProduct_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← dotProduct_add, ← add_mulVec]
  rw [hv, dotProduct_zero] at e
  have n1 := dotProduct_star_self_nonneg (Cᴴ *ᵥ v)
  have n2 := dotProduct_star_self_nonneg (Dmᴴ *ᵥ v)
  obtain ⟨z1, z2⟩ := (add_eq_zero_iff_of_nonneg n1 n2).mp e.symm
  have hC : Cᴴ *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp z1
  have hD : Dmᴴ *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp z2
  have : (A * Dmᴴ - B * Cᴴ) *ᵥ v = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hC, hD, mulVec_zero, mulVec_zero, sub_zero]
  rw [h, one_mulVec] at this
  exact hv0 this
end PositivityTheory.Rg.Sw.Glob
