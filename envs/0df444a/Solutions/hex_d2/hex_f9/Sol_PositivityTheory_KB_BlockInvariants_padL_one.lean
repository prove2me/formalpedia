-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.padL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:46.514499+00:00
-- url     : https://prove2.me/submissions/e0e4a8d5-18ac-4447-8169-902236ea4253

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution (n N : ℕ) : padL n N (one L n).1 + eL n N = (one L N).1 := by
  unfold padL eL one
  simp
  apply HS_ext
  intro w
  simp only [mat_add, mat_mkHS]
  ext i j
  unfold padM padMat
  by_cases h : (i : ℕ) < n ∧ (j : ℕ) < n
  · simp [h, Matrix.one_apply, Fin.ext_iff]
  · simp [h, Matrix.one_apply]
end PositivityTheory.KB.BlockInvariants
