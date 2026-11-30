-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.integral_transvection_mem_slIntegers_conjugate_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:24:04.424627+00:00
-- url     : https://prove2.me/submissions/e06df79e-d3d7-4da3-a578-7ddf8c61acca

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
theorem _root_.solution (π : 𝓞 L) {i j : Fin N} (h : i ≠ j) (t : 𝓞 L) :
    SpecialLinearGroup.transvection h (t : L) ∈ Kg L N π 0 := by
  show ∃ γ, dg L N π 0 * (mt L N) (SpecialLinearGroup.transvection h (t : L)) = (mo L N) γ * dg L N π 0
  refine ⟨SpecialLinearGroup.transvection h t, ?_⟩
  have hd : dg L N π 0 = 1 := by
    ext a b
    simp [dg, Matrix.diagonal, Matrix.one_apply]
  rw [hd, mo_tv]
  simp [mt, SpecialLinearGroup.transvection_coe, Matrix.transvection]
end PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
