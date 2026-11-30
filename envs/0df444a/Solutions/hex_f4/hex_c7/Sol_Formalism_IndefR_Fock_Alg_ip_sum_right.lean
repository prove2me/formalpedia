-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ip_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:14.926163+00:00
-- url     : https://prove2.me/submissions/cc94a2c1-a788-42fd-8795-f105c54222d8

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_94.hex_27.Thm_Formalism_IndefR_Fock_Alg_ip_zero_right
import Theorems.hex_b3.hex_27.Thm_Formalism_IndefR_Fock_Alg_ip_smul_right
import Theorems.hex_b9.hex_87.Thm_Formalism_IndefR_Fock_Alg_ip_add_right
import Theorems.hex_eb.hex_7f.Thm_P2M_Formalism_IndefR_Fock_Alg_sum_mem__052d103427aa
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
theorem _root_.solution (h : IsCCR Sm aP aM) (hs : IsSesq Sm ip) {β : Type} (S : Finset β) (c : β → ℂ)
    (f : β → X → ℂ) (hf : ∀ b ∈ S, f b ∈ Sm) {g : X → ℂ} (hg : g ∈ Sm) :
    ip g (∑ b ∈ S, c b • f b) = ∑ b ∈ S, starRingEnd ℂ (c b) * ip g (f b) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ip_zero_right hs h.zero_mem hg
  | @insert a s ha ih =>
    have hf' : ∀ b ∈ s, f b ∈ Sm := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have ha' : f a ∈ Sm := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ip_add_right hs (h.smul_mem _ _ ha') (sum_mem' h s c f hf') hg,
      ip_smul_right hs h.zero_mem _ ha' hg, ih hf']
end Formalism.IndefR.Fock.Alg
