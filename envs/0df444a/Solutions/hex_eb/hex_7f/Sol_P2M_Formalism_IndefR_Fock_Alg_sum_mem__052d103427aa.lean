-- Prove2me | solution 1 for P2M_Formalism_IndefR_Fock_Alg_sum_mem__052d103427aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:54:25.744327+00:00
-- url     : https://prove2.me/submissions/2448bd61-c3b3-4229-b3d8-48a859f441b4

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (h : IsCCR Sm aP aM) {β : Type} (S : Finset β) (c : β → ℂ) (f : β → X → ℂ)
    (hf : ∀ b ∈ S, f b ∈ Sm) : ∑ b ∈ S, c b • f b ∈ Sm := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h.zero_mem
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact h.add_mem _ _ (h.smul_mem _ _ (hf a (Finset.mem_insert_self a s)))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))
end Formalism.IndefR.Fock.Alg
