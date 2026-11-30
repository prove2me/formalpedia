-- Prove2me | solution 1 for MatchingLogic.Model.denoteSet_extendSignature_liftSignature_list
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:41:41.318553+00:00
-- url     : https://prove2.me/submissions/3e8441eb-2f61-4fa1-9e04-7be55c3c8349

module
public import Definitions.hex_62.hex_e7.Def_LeanPool_MatchingLogic_EntryIII_Countertheory
public import Definitions.hex_6c.hex_d6.Def_LeanPool_MatchingLogic_EntryIII_SignatureRestriction
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_34.hex_86.Def_LeanPool_MatchingLogic_EntryIII_SignatureReduction
public import Theorems.hex_92.hex_33.Thm_MatchingLogic_Model_denote_extendSignature_liftSignature
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_b6.hex_82.Thm_MatchingLogic_LocProvable_mp
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_4f.hex_b5.Thm_MatchingLogic_Provable_liftSignature
public import Theorems.hex_ab.hex_83.Thm_MatchingLogic_boxes_cons
public import Theorems.hex_4c.hex_b2.Thm_MatchingLogic_boxes_nil
public import Theorems.hex_31.hex_c8.Thm_MatchingLogic_denote_app
public import Theorems.hex_21.hex_89.Thm_MatchingLogic_denote_bot
public import Theorems.hex_de.hex_e0.Thm_MatchingLogic_denote_ex
public import Theorems.hex_63.hex_55.Thm_MatchingLogic_denote_imp
public import Theorems.hex_f9.hex_9f.Thm_MatchingLogic_denote_var
attribute [local simp] MatchingLogic.FV_app
attribute [local simp] MatchingLogic.FV_bot
attribute [local simp] MatchingLogic.FV_box
attribute [local simp] MatchingLogic.FV_boxes
attribute [local simp] MatchingLogic.FV_dia
attribute [local simp] MatchingLogic.FV_ex
attribute [local simp] MatchingLogic.FV_imp
attribute [local simp] MatchingLogic.FV_var
attribute [local simp] MatchingLogic.Model.reachWord_cons
attribute [local simp] MatchingLogic.Model.reachWord_nil
attribute [local simp] MatchingLogic.boxes_cons
attribute [local simp] MatchingLogic.boxes_nil
attribute [local simp] MatchingLogic.denote_app
attribute [local simp] MatchingLogic.denote_bot
attribute [local simp] MatchingLogic.denote_ex
attribute [local simp] MatchingLogic.denote_imp
attribute [local simp] MatchingLogic.denote_var



set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature} {Var : Type} [DecidableEq Var]
open MatchingLogic.Model
namespace MatchingLogic.Model
theorem _root_.solution [DecidableEq S.Sym]
    (F : Finset S.Sym) (M : Model (S.restrict F)) (rho : Var → M.carrier)
    (l : List (Pattern (S.restrict F) Var)) :
    (M.extendSignature F).denoteSet rho
        {delta | delta ∈ l.map (Pattern.liftSignature F)} =
      M.denoteSet rho {delta | delta ∈ l} := by
  ext u
  simp only [Model.denoteSet, Set.mem_iInter]
  change
    (∀ delta : Pattern S Var, delta ∈ l.map (Pattern.liftSignature F) →
      u ∈ (M.extendSignature F).denote rho delta) ↔
      (∀ delta : Pattern (S.restrict F) Var, delta ∈ l → u ∈ M.denote rho delta)
  constructor
  · intro h p hp
    have hmap : p.liftSignature F ∈ l.map (Pattern.liftSignature F) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    have hu := h (p.liftSignature F) hmap
    rwa [M.denote_extendSignature_liftSignature] at hu
  · intro h p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [M.denote_extendSignature_liftSignature]
    exact h q hq
end MatchingLogic.Model
