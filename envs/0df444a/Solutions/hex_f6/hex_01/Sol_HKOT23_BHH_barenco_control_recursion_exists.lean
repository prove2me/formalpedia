-- Prove2me | solution 1 for HKOT23.BHH.barenco_control_recursion_exists
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:44:14.682151+00:00
-- url     : https://prove2.me/submissions/842f7db7-fd6c-4e4c-abc3-9396f1f92d7b

import Mathlib
import Theorems.hex_80.hex_ac.Thm_HKOT23_BHH_unitary_square_root
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- The block-matrix identity behind the recursive controlled-unitary
construction in Barenco et al. The two summands label the borrowed
control bit; `flag` is the conjunction of the other controls. -/
theorem barenco_recursive_control_blocks {I : Type*} [Fintype I] [DecidableEq I]
    (V : Matrix.unitaryGroup I ℂ) (flag : Bool) :
    (if flag then Matrix.fromBlocks V.val 0 0 V.val else (1:Matrix (I ⊕ I) (I ⊕ I) ℂ))*
      (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
      (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val.conjTranspose)*
      (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
      (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val)=
      Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 (if flag then V.val*V.val else 1) := by
  have hL : V.val.conjTranspose*V.val=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.property
  have hR : V.val*V.val.conjTranspose=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property
  cases flag <;> simp only [Bool.false_eq_true,if_false,if_true,one_mul,mul_one,
    Matrix.fromBlocks_multiply,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,hL,hR]



end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) :
    ∃ V : Matrix.unitaryGroup I ℂ,V*V=U ∧ ∀ flag : Bool,
      (if flag then Matrix.fromBlocks V.val 0 0 V.val else (1:Matrix (I ⊕ I) (I ⊕ I) ℂ))*
        (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
        (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val.conjTranspose)*
        (if flag then Matrix.fromBlocks 0 (1:Matrix I I ℂ) 1 0 else 1)*
        (Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 V.val)=
        Matrix.fromBlocks (1:Matrix I I ℂ) 0 0 (if flag then U.val else 1) := by
  obtain ⟨V,hV⟩ := HKOT23.BHH.unitary_square_root U
  refine ⟨V,hV,?_⟩
  intro flag
  have he := HKOT23.BHH.barenco_recursive_control_blocks V flag
  have hv : V.val*V.val=U.val := congrArg Subtype.val hV
  rwa [hv] at he
