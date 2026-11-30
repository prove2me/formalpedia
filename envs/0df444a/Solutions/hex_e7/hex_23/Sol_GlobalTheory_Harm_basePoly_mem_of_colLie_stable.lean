-- Prove2me | solution 1 for GlobalTheory.Harm.basePoly_mem_of_colLie_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:33:28.975825+00:00
-- url     : https://prove2.me/submissions/cefc8406-9ee8-4aa9-86c3-f808cd10dc97

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_16.hex_05.Thm_GlobalTheory_Harm_colLie_lie
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_Harm_colLie_apply
import Theorems.hex_1d.hex_43.Thm_GlobalTheory_Harm_colLie_diag_comm
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_Harm_exists_eq_smul_basePoly
import Theorems.hex_e4.hex_f4.Thm_GlobalTheory_Harm_iSup_iInf_eigenspace_colLie
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_exists_highest_vector
import Theorems.hex_f5.hex_f5.Thm_GlobalTheory_highest_weight_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
variable [Fintype T] (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution {K : Type*} [Field K] [CharZero K]
    (W : Submodule K (Poly K T p q (Fin n))) (hW : W ≤ rowHighest K c c')
    (hs : ∀ t k l, ∀ w ∈ W, colLie K p q t k l w ∈ W) (hW0 : W ≠ ⊥) : basePoly K h c c' ∈ W := by
  classical
  have := Submodule.finiteDimensional_of_le hW
  obtain ⟨v, hv, hv0, hup, μ, hμ⟩ := exists_highest_vector (colLie K p q) colLie_diag_comm
    (iSup_iInf_eigenspace_colLie K T p q (Fin n)) W hs hW0
  obtain ⟨r, rfl⟩ := exists_eq_smul_basePoly h c c' (hW hv) μ
    (fun t => highest_weight_antitone _ (colLie_lie t) W (hs t) v hv hv0 _ (hup t) (hμ t))
    (fun t k l hkl => (colLie_apply t k l v).symm.trans (hup t k l hkl))
    fun t k => (colLie_apply t k k v).symm.trans (hμ t k)
  exact (W.smul_mem_iff (left_ne_zero_of_smul hv0)).1 hv
end GlobalTheory.Harm
