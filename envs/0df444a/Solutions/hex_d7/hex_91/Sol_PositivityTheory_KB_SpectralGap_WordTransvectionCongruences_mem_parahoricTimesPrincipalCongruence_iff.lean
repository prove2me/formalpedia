-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.mem_parahoricTimesPrincipalCongruence_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:24:05.085501+00:00
-- url     : https://prove2.me/submissions/328cd72a-4fe8-48e3-90a8-2484b72b6681

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
import Definitions.hex_0b.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_IntegralTransvectionMemSlIntegersConjugateZero
import Theorems.hex_88.hex_7c.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_mo_tv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
theorem _root_.solution (π : 𝓞 L) (hπ : (π : L) ≠ 0) {i j : Fin N} (h : i ≠ j) (hi : (i : ℕ) = 0) (t : 𝓞 L) :
    SpecialLinearGroup.transvection h ((t : L) / π) ∈ Kg L N π 1 := by
  show ∃ γ, dg L N π 1 * (mt L N) (SpecialLinearGroup.transvection h ((t : L) / π)) = (mo L N) γ * dg L N π 1
  refine ⟨SpecialLinearGroup.transvection h t, ?_⟩
  rw [mo_tv]
  have hj : ¬ ((j : ℕ) < 1) := by
    intro hj
    apply h
    ext
    omega
  have hi' : (i : ℕ) < 1 := by omega
  ext a b
  simp only [mt, dg, SpecialLinearGroup.coeMonoidHom_apply, SpecialLinearGroup.transvection_coe,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hab
    simp [h, hi', hj]
    field_simp
  · simp only [hab, if_false, add_zero]
    split_ifs <;> simp_all
end PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
