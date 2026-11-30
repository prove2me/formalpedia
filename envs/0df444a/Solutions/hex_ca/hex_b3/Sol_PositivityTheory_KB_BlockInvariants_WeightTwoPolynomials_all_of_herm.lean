-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.all_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:35:33.024175+00:00
-- url     : https://prove2.me/submissions/74c07c45-f6b9-45e5-a91d-be4b32dc6d26

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_e5.hex_39.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_grid
import Theorems.hex_f3.hex_c4.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_blk_add
import Theorems.hex_5d.hex_7a.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_blk_smul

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution (φ : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ →ₗ[ℂ] ℂ)
    (hH : ∀ d : W → Matrix (Fin m) (Fin m) ℂ, (∀ w, (d w).IsHermitian) → φ (tp q (blk d)) = 0)
    (d : W → Matrix (Fin m) (Fin m) ℂ) : φ (tp q (blk d)) = 0 := by
  set H : W → Matrix (Fin m) (Fin m) ℂ := fun w => (2 : ℂ)⁻¹ • (d w + (d w)ᴴ)
  set K : W → Matrix (Fin m) (Fin m) ℂ := fun w => ((2 : ℂ)⁻¹ * -Complex.I) • (d w - (d w)ᴴ)
  let M : Fin 2 → Matrix (Ix W m) (Ix W m) ℂ := ![blk H, blk K]
  have hM : ∀ c : Fin 2 → ℂ, ∑ k, c k • M k = blk (c 0 • H + c 1 • K) := by
    intro c
    simp [M, Fin.sum_univ_two, blk_add, blk_smul]
  have hall := grid φ M (fun _ => (Finset.range (q + 1)).image (Nat.cast : ℕ → ℂ))
    (fun _ => by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega)
    (fun c hc => by
      rw [hM]
      refine hH _ fun w => ?_
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hc 0)
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (hc 1)
      rw [← ha, ← hb]
      simp only [IsHermitian, Pi.add_apply, Pi.smul_apply, H, K, conjTranspose_add,
        conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      simp only [star_natCast, star_mul', star_inv₀, star_ofNat, star_neg, Complex.star_def,
        Complex.conj_I]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring)
  have := hall ![1, Complex.I]
  rw [hM] at this
  have e : d = (![1, Complex.I] : Fin 2 → ℂ) 0 • H + (![1, Complex.I] : Fin 2 → ℂ) 1 • K := by
    funext w
    ext i j
    simp only [Pi.add_apply, Pi.smul_apply, H, K, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (2 : ℂ)⁻¹ * (d w i j - (d w)ᴴ i j) * Complex.I_sq
  rw [e]
  exact this
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
