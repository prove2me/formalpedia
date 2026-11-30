-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.Cg.prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:43.227787+00:00
-- url     : https://prove2.me/submissions/9e1b5357-b190-4c7e-a7cf-ca84ff299994

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_88.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_refl
import Theorems.hex_c7.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_mul
import Theorems.hex_7b.hex_d7.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ge_prod
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
namespace Cg
theorem _root_.solution {ι : Type} (s : Finset ι) {f g : ι → C} (hf : ∀ i ∈ s, V.Ge 0 (f i)) (hg : ∀ i ∈ s, V.Ge 0 (g i))
    {δ : ℝ} (h : ∀ i ∈ s, Cg V δ (f i) (g i)) : Cg V δ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  revert hf hg h
  refine Finset.induction_on s ?_ ?_
  · intro _ _ _
    rw [Finset.prod_empty, Finset.prod_empty]
    exact Cg.refl δ 1
  · intro a s ha ih hf hg h
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Cg.mul (hf a (Finset.mem_insert_self a s)) (ge_prod s fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi)))
end Cg
end Formalism.L2.FormalSeriesBounds.IndAr
