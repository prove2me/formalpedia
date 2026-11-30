-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.sw2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:44:07.289135+00:00
-- url     : https://prove2.me/submissions/5259e306-5f36-405d-9d04-2bdad3cbaabc

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_1c.hex_a4.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_eq_blk
import Theorems.hex_1a.hex_65.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_herm_of_unit
import Theorems.hex_ca.hex_b3.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_all_of_herm
import Theorems.hex_f6.hex_2d.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_compat_of_comm
import Theorems.hex_2c.hex_1f.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_sym_of_comm
import Theorems.hex_e3.hex_af.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_decomp
import Theorems.hex_89.hex_1b.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_sum_perm_mt
import Theorems.hex_68.hex_37.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_sym_zero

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
open WeightTwoPolynomials
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : PlacePermOperatorCommutantSpan := by
  intro W _ _ m q Z hZ
  by_contra hZS
  obtain ⟨φ, hφZ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hZS inferInstance
  have hφ : ∀ y ∈ Submodule.span ℂ {M | ∃ d : W → Matrix (Fin m) (Fin m) ℂ,
      (∀ w, d w ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧ M = tp q (blk d)}, φ y = 0 := by
    intro y hy
    have : φ y ∈ (Submodule.span ℂ _).map φ := Submodule.mem_map_of_mem hy
    rw [hφS] at this
    exact (Submodule.mem_bot ℂ).1 this
  have hU : ∀ d : W → Matrix (Fin m) (Fin m) ℂ, (∀ w, d w ∈ unitaryGroup (Fin m) ℂ) →
      φ (tp q (blk d)) = 0 := fun d hd => hφ _ (Submodule.subset_span ⟨d, hd, rfl⟩)
  have hAll := all_of_herm φ (herm_of_unit φ hU)
  apply hφZ
  have hfac : ((Nat.factorial q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero q)
  have hdec := congrArg φ (decomp Z (sym_of_comm Z hZ))
  rw [map_smul, smul_eq_mul, map_sum] at hdec
  have hterm : ∀ I J, φ (Z I J • symU I J) = 0 := by
    intro I J
    rw [map_smul, smul_eq_mul]
    by_cases h : Z I J = 0
    · rw [h, zero_mul]
    · have hc := compat_of_comm Z hZ I J h
      have h0 : ∀ t : Fin q → ℂ, φ (tp q (∑ j, t j • Matrix.single (I j) (J j) (1 : ℂ))) = 0 := by
        intro t
        rw [eq_blk (∑ j, t j • Matrix.single (I j) (J j) (1 : ℂ))]
        · exact hAll _
        · intro x y hxy
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg, mul_zero]
          rintro ⟨rfl, rfl⟩
          exact hxy (hc j)
      have hs := sym_zero φ (fun j => Matrix.single (I j) (J j) (1 : ℂ)) h0
      rw [sum_perm_mt _ I J fun _ => rfl] at hs
      rw [hs, mul_zero]
  simp only [map_sum, hterm, Finset.sum_const_zero] at hdec
  exact (mul_eq_zero.1 hdec).resolve_left hfac
end PositivityTheory.KB.BlockInvariants
