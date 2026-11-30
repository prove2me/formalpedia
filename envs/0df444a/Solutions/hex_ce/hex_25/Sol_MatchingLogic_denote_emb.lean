-- Prove2me | solution 1 for MatchingLogic.denote_emb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:22:14.638831+00:00
-- url     : https://prove2.me/submissions/8f8f7197-121c-45dd-ad49-0329e52cc49b

module
public import Definitions.hex_17.hex_93.Def_LeanPool_MatchingLogic_ProofSystem
public import Definitions.hex_69.hex_7a.Def_LeanPool_MatchingLogic_EntryPoints
public import Definitions.hex_b2.hex_3f.Def_LeanPool_MatchingLogic_Soundness
public import Mathlib.Data.Set.Insert
public import Definitions.hex_c6.hex_3e.Def_LeanPool_MatchingLogic_Definedness
public import Theorems.hex_45.hex_73.Thm_MatchingLogic_AgreeOn_update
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
namespace MatchingLogic
theorem _root_.solution (M : Model S) (ρ : Var → M.carrier) (φ : Pattern S Var) :
    (expand M).denote ρ (emb φ) = M.denote ρ φ := by
  unfold expand
  induction φ generalizing ρ with
  | var x => rfl
  | bot => rfl
  | app σ f ih =>
      simp only [emb, denote_app]
      ext u
      constructor
      · rintro ⟨a, ha, hu⟩
        refine ⟨a, ?_, hu⟩
        intro i
        have hi := Set.ext_iff.mp (ih i ρ) (a i)
        exact hi.mp (by simpa only using ha i)
      · rintro ⟨a, ha, hu⟩
        refine ⟨a, ?_, hu⟩
        intro i
        have hi := Set.ext_iff.mp (ih i ρ) (a i)
        exact hi.mpr (by simpa only using ha i)
  | imp φ ψ ihφ ihψ =>
      simp only [emb, denote_imp]
      rw [ihφ, ihψ]
  | ex x φ ih =>
      simp only [emb, denote_ex]
      ext u
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (ih (Function.update ρ x a)) ▸ ha⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, (ih (Function.update ρ x a)).symm ▸ ha⟩
end MatchingLogic
