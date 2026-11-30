-- Prove2me | solution 1 for Scott1982.InfoSys.LamConN_fun_FunCon_atom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:15.245012+00:00
-- url     : https://prove2.me/submissions/106b380f-d290-4da9-b7bd-392963639081

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_66.hex_61.Thm_Scott1982_InfoSys_LamConN_empty
import Theorems.hex_46.hex_74.Thm_Scott1982_InfoSys_LamConN_exists_FunCon
import Theorems.hex_a7.hex_c8.Thm_Scott1982_InfoSys_LamConN_FunCon_mono_atom
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A (n + 1) u)
    {s : Finset (List (RawLamToken α) × List (RawLamToken α))}
    (hs : s ⊆ lamFunFinset u) (hIn : LamConN A n (lamInputUnion s))
    (hF : lamFunFinset (lamInputUnion s) = ∅) :
    LamConN A n (lamOutputUnion s) := by
  if hempty : s = ∅ then
    subst hempty
    simpa [lamOutputUnion_empty] using LamConN_empty A n
  else
    have hne : lamFunFinset u ≠ ∅ := by
      obtain ⟨p, hp⟩ := Finset.nonempty_of_ne_empty hempty
      exact Finset.ne_empty_of_mem (hs hp)
    rcases LamConN_exists_FunCon A hu hne with ⟨k, hk, _, _, hFun⟩
    have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
    exact LamConN_FunCon_mono_atom A hkn hFun hs hIn hF
end Scott1982.InfoSys
