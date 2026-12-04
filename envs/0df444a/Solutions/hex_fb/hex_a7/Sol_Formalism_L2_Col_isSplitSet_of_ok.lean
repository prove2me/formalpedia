-- Prove2me | solution 1 for Formalism.L2.Col.isSplitSet_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:42.263468+00:00
-- url     : https://prove2.me/submissions/955f8b4c-f790-4086-a5c5-8016b0f1be40

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Theorems.hex_af.hex_c0.Thm_Formalism_L2_Col_rlh_conjPl_eq
import Theorems.hex_c8.hex_6e.Thm_Formalism_L2_Col_rlh_conjP_conjP
import Theorems.hex_0e.hex_d1.Thm_Formalism_L2_Col_rlh_vGs_not_conj
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {X : Fields} {Pr : Primes X}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) : Formalism.L2.DIV.IsSplitSet (Pr.vT u ∪ Pr.vGs) := by
  intro PP hP PP' hP' hc
  have e := rlh_conjPl_eq hc
  rcases Finset.mem_union.mp hP with h | h <;> rcases Finset.mem_union.mp hP' with h' | h'
  · exact (moveHyp_of_ok hPr u ⟨PP, h⟩).st ⟨PP', h'⟩ e
  · exact ((moveHyp_of_ok hPr u ⟨PP, h⟩).sg ⟨PP', h'⟩).2 e
  · refine ((moveHyp_of_ok hPr u ⟨PP', h'⟩).sg ⟨PP, h⟩).2 ?_
    show PP = conjPrime₂ PP'
    rw [e, rlh_conjP_conjP]
  · exact rlh_vGs_not_conj hPr h h' e
end Formalism.L2.Col
