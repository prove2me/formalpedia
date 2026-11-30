-- Prove2me | solution 1 for MatchingLogic.IsMCS.singleton_argument_locConsistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:31:23.085865+00:00
-- url     : https://prove2.me/submissions/3e0307d5-53f7-482f-adef-0c5cef5c206e

module
public import Definitions.hex_a5.hex_5a.Def_LeanPool_MatchingLogic_EntryIII_Witnessed
public import Definitions.hex_38.hex_e9.Def_LeanPool_MatchingLogic_EntryIII_MCSAlpha
public import Definitions.hex_d0.hex_6b.Def_LeanPool_MatchingLogic_EntryIII_CanonicalCore
public import Theorems.hex_78.hex_a9.Thm_MatchingLogic_CanonicalCarrier_coe_mk
public import Theorems.hex_1c.hex_42.Thm_MatchingLogic_mem_canonicalInterp
public import Theorems.hex_3b.hex_11.Thm_MatchingLogic_canonicalModel_interp
public import Theorems.hex_ab.hex_2c.Thm_MatchingLogic_LocProvable_provable_empty
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_c3.hex_06.Thm_MatchingLogic_IsMCS_mem_of_provable_imp
public import Theorems.hex_26.hex_7c.Thm_MatchingLogic_LocProvable_deduction_insert
public import Theorems.hex_b5.hex_e9.Thm_MatchingLogic_LocProvable_of_mem
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_52.hex_bd.Thm_MatchingLogic_Provable_imp_trans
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


attribute [local simp] MatchingLogic.CanonicalCarrier.coe_mk
attribute [local simp] MatchingLogic.mem_canonicalInterp
attribute [local simp] MatchingLogic.canonicalModel_interp

set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
open Set
variable {S : Signature}
noncomputable section
attribute [local instance] MatchingLogic.instDecidableEqPatternNatCanonicalCore
namespace MatchingLogic
namespace IsMCS
theorem _root_.solution
    {Gamma : Set (Pattern S Nat)} (hM : IsMCS Gamma)
    {sigma : S.Sym} {args : Fin (S.arity sigma) → Pattern S Nat}
    (happ : Pattern.app sigma args ∈ Gamma) (i : Fin (S.arity sigma)) :
    LocConsistent ({args i} : Set (Pattern S Nat)) := by
  intro hbad
  have hbad' : LocProvable
      (insert (args i) (∅ : Set (Pattern S Nat))) (.bot : Pattern S Nat) := by
    simpa only [insert_empty_eq] using hbad
  have hargbot : Provable (∅ : Set (Pattern S Nat))
      (.imp (args i) .bot) :=
    (LocProvable.deduction_insert hbad').provable_empty
  have hframe : Provable (∅ : Set (Pattern S Nat))
      (.imp (.app sigma args) (.app sigma (Function.update args i .bot))) := by
    have h := Provable.framing (Γ := (∅ : Set (Pattern S Nat)))
      (σ := sigma) (i := i) (args := args) hargbot
    simpa only [Function.update_eq_self] using h
  have hprop : Provable (∅ : Set (Pattern S Nat))
      (.imp (.app sigma (Function.update args i .bot)) .bot) :=
    Provable.propBot
  have happbot : Provable (∅ : Set (Pattern S Nat))
      (.imp (.app sigma args) .bot) := hframe.imp_trans hprop
  have hbot : (.bot : Pattern S Nat) ∈ Gamma :=
    hM.mem_of_provable_imp happ happbot
  exact hM.1 (LocProvable.of_mem hbot)
end IsMCS
end MatchingLogic
