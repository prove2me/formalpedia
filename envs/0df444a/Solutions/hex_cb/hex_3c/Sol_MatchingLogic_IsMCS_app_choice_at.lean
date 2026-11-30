-- Prove2me | solution 1 for MatchingLogic.IsMCS.app_choice_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:31:23.584811+00:00
-- url     : https://prove2.me/submissions/4c7ace4c-0610-4c24-a833-663952358986

module
public import Definitions.hex_d7.hex_0d.Def_LeanPool_MatchingLogic_EntryIII_LocalTheory
public import Definitions.hex_38.hex_e9.Def_LeanPool_MatchingLogic_EntryIII_MCSAlpha
public import Definitions.hex_f1.hex_53.Def_LeanPool_MatchingLogic_EntryIII_CanonicalChoice
public import Theorems.hex_07.hex_2e.Thm_MatchingLogic_Provable_and_decide
public import Theorems.hex_33.hex_2f.Thm_MatchingLogic_FV_app
public import Theorems.hex_0d.hex_c7.Thm_MatchingLogic_FV_bot
public import Theorems.hex_ef.hex_99.Thm_MatchingLogic_FV_box
public import Theorems.hex_83.hex_a5.Thm_MatchingLogic_FV_boxes
public import Theorems.hex_d3.hex_5b.Thm_MatchingLogic_FV_dia
public import Theorems.hex_68.hex_50.Thm_MatchingLogic_FV_ex
public import Theorems.hex_18.hex_b5.Thm_MatchingLogic_FV_imp
public import Theorems.hex_50.hex_49.Thm_MatchingLogic_FV_var
public import Theorems.hex_c3.hex_06.Thm_MatchingLogic_IsMCS_mem_of_provable_imp
public import Theorems.hex_4a.hex_54.Thm_MatchingLogic_IsMCS_or_mem_iff
public import Theorems.hex_b6.hex_82.Thm_MatchingLogic_LocProvable_mp
public import Theorems.hex_19.hex_c2.Thm_MatchingLogic_Model_reachWord_cons
public import Theorems.hex_65.hex_f8.Thm_MatchingLogic_Model_reachWord_nil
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
    (hM : IsMCS Gamma) {sigma : S.Sym}
    (args : Fin (S.arity sigma) -> Pattern S Nat)
    (i : Fin (S.arity sigma)) (psi : Pattern S Nat)
    (happ : Pattern.app sigma args ∈ Gamma) :
    ∃ b : Bool,
      Pattern.app sigma
        (Function.update args i
          (Pattern.and (args i) (if b then psi else Pattern.nt psi))) ∈ Gamma := by
  let pos : Pattern S Nat := Pattern.and (args i) psi
  let neg : Pattern S Nat := Pattern.and (args i) (Pattern.nt psi)
  have hframe0 := Provable.framing (Γ := (∅ : Set (Pattern S Nat)))
    (σ := sigma) (i := i) (args := args)
    (Provable.and_decide (Gamma := (∅ : Set (Pattern S Nat))) (args i) psi)
  have hframe : Provable (∅ : Set (Pattern S Nat))
      (.imp (.app sigma args)
        (.app sigma (Function.update args i (Pattern.or pos neg)))) := by
    simpa [pos, neg] using hframe0
  have hdisjArg : Pattern.app sigma
      (Function.update args i (Pattern.or pos neg)) ∈ Gamma :=
    hM.mem_of_provable_imp happ hframe
  have hdisjApp : Pattern.or
      (.app sigma (Function.update args i pos))
      (.app sigma (Function.update args i neg)) ∈ Gamma :=
    hM.mem_of_provable_imp hdisjArg
      (Provable.propOr (Γ := (∅ : Set (Pattern S Nat)))
        (σ := sigma) (i := i) (args := args) (φ₁ := pos) (φ₂ := neg))
  rcases hM.or_mem_iff.mp hdisjApp with hpos | hneg
  · exact ⟨true, by simpa [pos] using hpos⟩
  · exact ⟨false, by simpa [neg] using hneg⟩
end IsMCS
end MatchingLogic
