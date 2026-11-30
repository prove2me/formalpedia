-- Prove2me | solution 1 for MatchingLogic.IsMCS.witnessPush_freshTrace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:38:05.941799+00:00
-- url     : https://prove2.me/submissions/1b901dd7-bdfd-4a80-a415-22786d439aa0

module
public import Definitions.hex_f0.hex_4f.Def_LeanPool_MatchingLogic_EntryIII_WitnessPush
public import Definitions.hex_a5.hex_5a.Def_LeanPool_MatchingLogic_EntryIII_Witnessed
public import Definitions.hex_69.hex_72.Def_LeanPool_MatchingLogic_EntryIII_Alpha
public import Definitions.hex_38.hex_e9.Def_LeanPool_MatchingLogic_EntryIII_MCSAlpha
public import Definitions.hex_ff.hex_7d.Def_LeanPool_MatchingLogic_EntryIII_FreshWitnessElim
public import Theorems.hex_79.hex_ad.Thm_MatchingLogic_IsMCS_exList_freshWitness_elim
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_c3.hex_06.Thm_MatchingLogic_IsMCS_mem_of_provable_imp
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
public import Theorems.hex_10.hex_45.Thm_MatchingLogic_Pattern_FV_subset_allVars
public import Theorems.hex_f0.hex_fd.Thm_MatchingLogic_Provable_witnessPush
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
namespace IsMCS
theorem _root_.solution {Gamma : Set (Pattern S Nat)}
    (hM : IsMCS Gamma) (hW : FreshWitnessed Gamma) {sigma : S.Sym}
    (Phi : Fin (S.arity sigma) -> Pattern S Nat) (p : Pattern S Nat)
    (x : Nat) (y : Fin (S.arity sigma) -> Nat)
    (hyinj : Function.Injective y)
    (hyfreshP : forall i, y i ∉ p.allVars)
    (hyfreshPhi : forall i j, y i ∉ (Phi j).allVars)
    (happ : Pattern.app sigma Phi ∈ Gamma) :
    ∃ z : List Nat,
      Pattern.FreshExListTrace (List.ofFn y) z
        (.app sigma (fun i => Pattern.and (Phi i)
          (.imp (.ex x p) (Pattern.captureAvoidingSubst x (y i) p)))) ∧
      Pattern.substList (List.ofFn y) z
        (.app sigma (fun i => Pattern.and (Phi i)
          (.imp (.ex x p) (Pattern.captureAvoidingSubst x (y i) p)))) ∈ Gamma := by
  let body : Pattern S Nat := .app sigma (fun i => Pattern.and (Phi i)
    (.imp (.ex x p) (Pattern.captureAvoidingSubst x (y i) p)))
  have hpush : Provable (∅ : Set (Pattern S Nat))
      (.imp (.app sigma Phi) (Pattern.exList (List.ofFn y) body)) := by
    simpa [body] using Provable.witnessPush Phi p x y hyinj
      (fun i h => hyfreshP i (p.FV_subset_allVars h))
      (fun i j h => hyfreshPhi i j ((Phi j).FV_subset_allVars h))
  have hnested : Pattern.exList (List.ofFn y) body ∈ Gamma :=
    hM.mem_of_provable_imp happ hpush
  have hnodup : (List.ofFn y).Nodup := by
    rw [List.nodup_ofFn]
    exact hyinj
  simpa [body] using hM.exList_freshWitness_elim hW (List.ofFn y) hnodup body hnested
end IsMCS
end MatchingLogic
