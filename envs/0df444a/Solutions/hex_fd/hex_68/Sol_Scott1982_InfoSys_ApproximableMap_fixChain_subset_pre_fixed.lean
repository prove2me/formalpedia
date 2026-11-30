-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.fixChain_subset_pre_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:22:03.551138+00:00
-- url     : https://prove2.me/submissions/6ee65d93-ef20-4294-aa30-47fc5d9cff00

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_5e.hex_6d.Thm_Scott1982_Constructive_subset_funion_right
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_23.hex_05.Thm_Scott1982_InfoSys_mem_approxMap_toElement
import Theorems.hex_be.hex_b9.Thm_Scott1982_InfoSys_proposition_2_3_ii
import Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement


section
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
namespace ApproximableMap
private theorem rel_of_mem_approx (f : ApproximableMap A A)
    {w : Finset (FunToken A A)}
    (hw : ↑w ⊆ (approxMap_toElement A A f).carrier) {p : FunToken A A}
    (hp : p ∈ w) : f.rel p.val.1 p.val.2 := by
  simpa [mem_approxMap_toElement] using hw (Finset.mem_coe.2 hp)
end ApproximableMap
end InfoSys
end Scott1982
end

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A A) (x : A.Element)
    (hpre : f.toElement x ≤ x) {w : Finset (FunToken A A)}
    (hw : ↑w ⊆ (approxMap_toElement A A f).carrier) {n : Nat} {u : Finset α}
    (h : FixChain A w n u) : ↑u ⊆ x.carrier := by
  induction n generalizing u with
  | zero =>
    intro b hb
    rw [h] at hb
    exact False.elim (Finset.notMem_empty b hb)
  | succ n ih =>
    obtain ⟨u0, hu0, hu0C, huC, hEnt⟩ := h
    have hu0_sub := ih hu0
    obtain ⟨_, s, hs, hIn, hOut⟩ := hEnt
    have hps : ∀ q ∈ s, f.rel q.val.1 q.val.2 := fun q hq =>
      rel_of_mem_approx A f hw (hs hq)
    have hin : funInputUnion A A s ∈ A.Con :=
      A.con_subset
        (proposition_2_3_ii A hu0C (entSet_inputUnion_of_ent A A hIn))
        (subset_funion_right _ _)
    have hrel : f.rel (funInputUnion A A s) (funOutputUnion A A s) :=
      rel_input_output_union A A f s hps hin
    have hrel' : f.rel u0 (funOutputUnion A A s) :=
      f.mono hrel (entSet_inputUnion_of_ent A A hIn)
        (proposition_2_3_iii A (f.rel_cod hrel)) hu0C (f.rel_cod hrel)
    have hrel'' : f.rel u0 u :=
      f.mono hrel' (proposition_2_3_iii A hu0C) hOut hu0C huC
    intro b hb
    have hsing : f.rel u0 {b} :=
      f.mono hrel'' (proposition_2_3_iii A hu0C)
        (fun z hz => by
          rw [Finset.mem_singleton] at hz; subst hz
          exact A.ent_refl huC hb)
        hu0C (A.con_sing b)
    exact hpre ⟨u0, hu0_sub, hsing⟩
end Scott1982.InfoSys.ApproximableMap
