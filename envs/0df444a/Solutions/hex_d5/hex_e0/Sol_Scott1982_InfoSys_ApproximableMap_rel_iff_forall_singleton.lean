-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.rel_iff_forall_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:26:17.299299+00:00
-- url     : https://prove2.me/submissions/2466b1f3-4f20-4088-b82f-a23d2fe220d2

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
import Theorems.hex_29.hex_49.Thm_Scott1982_InfoSys_entSet_empty
import Theorems.hex_e3.hex_99.Thm_Scott1982_InfoSys_proposition_2_3_iii
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : InfoSys α} {B : InfoSys β}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (f : ApproximableMap A B)
    {u : Finset α} {v : Finset β} (hu : u ∈ A.Con) (hv : v ∈ B.Con) :
    f.rel u v ↔ ∀ Y ∈ v, f.rel u ({Y} : Finset β) := by
  constructor
  · intro hrel Y hY
    exact f.mono hrel (proposition_2_3_iii A hu)
      (fun Z hZ => by
        rw [Finset.mem_singleton] at hZ
        subst hZ
        exact B.ent_refl hv hY)
      hu (B.con_sing Y)
  · intro hsing
    induction v using Finset.induction_on with
    | empty =>
      exact f.mono f.empty_rel (A.entSet_empty u) (B.entSet_empty ∅) hu B.con_empty
    | insert a s ha ih =>
      have hv' : insert a s ∈ B.Con := hv
      have hsCon : s ∈ B.Con := B.con_subset hv' (Finset.subset_insert a s)
      have h1 : f.rel u {a} := hsing a (Finset.mem_insert_self a s)
      have h2 : f.rel u s :=
        ih hsCon fun Y hY => hsing Y (Finset.mem_insert_of_mem hY)
      have hU : f.rel u ({a} ∪' s) := f.union_right h1 h2
      have hfun : ({a} : Finset β) ∪' s = insert a s := by
        ext x
        constructor
        · intro hx
          rcases mem_funion.mp hx with ha | hs
          · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ha))
          · exact Finset.mem_insert_of_mem hs
        · intro hx
          rcases Finset.mem_insert.mp hx with ha | hs
          · exact mem_funion.mpr (Or.inl (Finset.mem_singleton.mpr ha))
          · exact mem_funion.mpr (Or.inr hs)
      simpa [hfun] using hU
end Scott1982.InfoSys.ApproximableMap
