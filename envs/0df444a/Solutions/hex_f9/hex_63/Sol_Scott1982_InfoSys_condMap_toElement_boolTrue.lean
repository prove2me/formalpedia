-- Prove2me | solution 1 for Scott1982.InfoSys.condMap_toElement_boolTrue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:46.779365+00:00
-- url     : https://prove2.me/submissions/eb335826-c3f3-468b-bf57-08ba35d935b9

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
import Theorems.hex_f6.hex_46.Thm_Scott1982_InfoSys_not_ent_tru_fls
import Theorems.hex_48.hex_76.Thm_Scott1982_InfoSys_not_emptyEntails_singleton_tru
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_e5.hex_a5.Thm_Scott1982_InfoSys_botElement_le
import Theorems.hex_bd.hex_f1.Thm_Scott1982_InfoSys_subset_closure
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open ApproximableMap
namespace Scott1982.InfoSys
theorem _root_.solution (x y : A.Element) :
    (condMap A x y).toElement boolTrue = x := by
  apply le_antisymm
  · intro Z ⟨u, hu, ⟨huC, _, hE, ht, _⟩⟩
    rcases boolCon_trichotomy huC with hEmp | hTru | hFls
    · exact (botElement_le A x)
        (emptyEntails_mem_botElement A (hE hEmp Z (Finset.mem_singleton_self _)))
    · exact ht hTru (Finset.mem_coe.2 (Finset.mem_singleton_self _))
    · exfalso
      obtain ⟨⟨_, _⟩, hAll⟩ := hFls
      have : boolSat .isTrue .fls := hAll .isTrue fun t ht' =>
        (hu (Finset.mem_coe.2 ht')).2 .isTrue fun s hs => by
          have : s = .tru := Finset.mem_singleton.mp hs
          subst this; trivial
      simp only [boolSat] at this
  · intro Z hZ
    refine ⟨{BoolToken.tru}, ?_, boolSystem.con_sing _, A.con_sing _, ?_, ?_, ?_⟩
    · intro t ht
      have : t = .tru := Finset.mem_singleton.mp (Finset.mem_coe.1 ht)
      subst this
      exact (boolSystem.subset_closure (boolSystem.con_sing _))
        (Finset.mem_coe.2 (Finset.mem_singleton_self _))
    · exact fun hEmp => False.elim (not_emptyEntails_singleton_tru hEmp)
    · intro _ z hz
      have : z = Z := Finset.mem_singleton.mp (Finset.mem_coe.1 hz)
      subst this; exact hZ
    · exact fun hFls => False.elim (not_ent_tru_fls hFls)
end Scott1982.InfoSys
