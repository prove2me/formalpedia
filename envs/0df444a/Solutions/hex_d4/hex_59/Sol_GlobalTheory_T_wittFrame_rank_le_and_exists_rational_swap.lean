-- Prove2me | solution 1 for GlobalTheory.T.wittFrame_rank_le_and_exists_rational_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:08:41.569434+00:00
-- url     : https://prove2.me/submissions/e1a36bc9-05e8-4ea6-aafc-773167fd7c79

import Mathlib
import Definitions.hex_7a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameRankLeAndExistsRationalSwap
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameRankLeAndExistsRationalSwapStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_ResidueEisenstein_Swap_two_mul_le_and_exists_ratPts_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → 2 * (r + 1) ≤ n ∧ ∃ w ∈ ratPts σ J, (matHom _ σ J w).1 * adMat F Y = adMat F X ∧ (matHom _ σ J w).1 * adMat F X = adMat F Y := by
  first | exact @GlobalTheory.ResidueEisenstein.Swap.two_mul_le_and_exists_ratPts_swap | exact GlobalTheory.ResidueEisenstein.Swap.two_mul_le_and_exists_ratPts_swap | (intros; apply GlobalTheory.ResidueEisenstein.Swap.two_mul_le_and_exists_ratPts_swap <;> assumption)
end _root_.GlobalTheory.T
