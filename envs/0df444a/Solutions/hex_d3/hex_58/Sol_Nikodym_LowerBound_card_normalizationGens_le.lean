-- Prove2me | solution 1 for Nikodym.LowerBound.card_normalizationGens_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:52:47.493124+00:00
-- url     : https://prove2.me/submissions/e601a3ef-4bd9-4504-8591-4fe2b27d72f9

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_3f.hex_f5.Thm_Nikodym_LowerBound_card_finsuppAntidiag_le_choose
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le
import Theorems.hex_85.hex_4e.Thm_Nikodym_LowerBound_card_exponentsLE
import Theorems.hex_26.hex_5a.Thm_Nikodym_LowerBound_mem_exponentsLE


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin N) K)} {s : ℕ}
    {y : Fin s → MvPolynomial (Fin N) K} {r t m : ℕ} (hs : s ≤ m + 1) :
    (normalizationGens J y r t).card ≤ (r + N).choose N * (t + m).choose m := by
  classical
  rw [normalizationGens]
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((t + m).choose m) fun β _ ↦ ?_).trans ?_
  · exact Finset.card_image_le.trans (card_finsuppAntidiag_le_choose hs (Nat.sub_le _ _))
  · rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    rw [← card_exponentsLE N r]
    refine Finset.card_le_card fun β hβ ↦ ?_
    rw [Finset.mem_filter] at hβ
    exact mem_exponentsLE.mpr hβ.2.le
end Nikodym.LowerBound
