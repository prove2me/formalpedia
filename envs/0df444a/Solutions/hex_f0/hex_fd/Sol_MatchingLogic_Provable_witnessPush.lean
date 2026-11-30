-- Prove2me | solution 1 for MatchingLogic.Provable.witnessPush
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:32:04.923232+00:00
-- url     : https://prove2.me/submissions/e59e1813-6c62-4e44-ad91-f984726ee971

module
public import Definitions.hex_f2.hex_f7.Def_LeanPool_MatchingLogic_EntryIII_CaptureAvoiding
public import Definitions.hex_69.hex_72.Def_LeanPool_MatchingLogic_EntryIII_Alpha
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_f0.hex_4f.Def_LeanPool_MatchingLogic_EntryIII_WitnessPush
public import Theorems.hex_6b.hex_45.Thm_MatchingLogic_Pattern_captureAvoidingSubst_not_mem_FV_of_ne
public import Theorems.hex_09.hex_27.Thm_MatchingLogic_Provable_witnessPushArg
public import Theorems.hex_91.hex_75.Thm_MatchingLogic_Provable_app_exists_list
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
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



set_option autoImplicit true
@[expose] public section
public section
open MatchingLogic
variable {S : Signature}
namespace MatchingLogic
namespace Provable
theorem _root_.solution {sigma : S.Sym}
    (Phi : Fin (S.arity sigma) -> Pattern S Nat) (phi : Pattern S Nat)
    (x : Nat) (y : Fin (S.arity sigma) -> Nat)
    (hyinj : Function.Injective y)
    (hyphi : forall i, y i ∉ FV phi)
    (hyPhi : forall i j, y i ∉ FV (Phi j)) :
    Provable (∅ : Set (Pattern S Nat))
      (.imp (.app sigma Phi)
        (Pattern.exList (List.ofFn y)
          (.app sigma (fun i => Pattern.and (Phi i)
            (.imp (.ex x phi)
              (Pattern.captureAvoidingSubst x (y i) phi)))))) := by
  let body : Fin (S.arity sigma) -> Pattern S Nat := fun i =>
    Pattern.and (Phi i)
      (.imp (.ex x phi) (Pattern.captureAvoidingSubst x (y i) phi))
  have hargs : forall i, Provable (∅ : Set (Pattern S Nat))
      (.imp (Phi i) (.ex (y i) (body i))) := by
    intro i
    simpa [body] using
      (Provable.witnessPushArg (Gamma := (∅ : Set (Pattern S Nat)))
        (x := x) (y := y i) (phi := phi) (Phi := Phi i)
        (hyphi i) (hyPhi i i))
  have happ : Provable (∅ : Set (Pattern S Nat))
      (.imp (.app sigma Phi) (.app sigma (fun i => .ex (y i) (body i)))) :=
    Provable.app_mono hargs
  have hfresh : forall i j, i ≠ j -> y i ∉ FV (body j) := by
    intro i j hij
    have hyne : y i ≠ y j := hyinj.ne hij
    have hca : y i ∉ FV (Pattern.captureAvoidingSubst x (y j) phi) :=
      Pattern.captureAvoidingSubst_not_mem_FV_of_ne hyne (hyphi i)
    simp [body, Pattern.and, Pattern.nt, hyPhi i j, hyphi i, hca]
  exact happ.imp_trans (by
    simpa [body] using
      (Provable.app_exists_list (Gamma := (∅ : Set (Pattern S Nat)))
        (sigma := sigma) y body hfresh))
end Provable
end MatchingLogic
