-- Prove2me | solution 1 for Automata.choueka_lang_regular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T04:51:01.96081+00:00
-- url     : https://prove2.me/submissions/065d187d-f35c-429f-ba9a-d98a63542d18

import Definitions.hex_ef.hex_15.Def_AutomataTheory_Languages_RegLang
import Definitions.hex_8d.hex_f3.Def_AutomataTheory_Mathlib_InfGraphRamsey
import Definitions.hex_9a.hex_82.Def_AutomataTheory_Languages_ChouekaLemma
import Theorems.hex_30.hex_fd.Thm_Automata_choueka_lang_decomp_lemma
import Theorems.hex_d7.hex_82.Thm_Automata_choueka_lang_reg_lemma_3
import Theorems.hex_69.hex_ca.Thm_Automata_choueka_lang_reg_lemma_4
import Theorems.hex_f3.hex_5e.Thm_reg_lang_biUnion
import Theorems.hex_66.hex_00.Thm_reg_lang_compl
import Theorems.hex_cd.hex_ac.Thm_reg_lang_concat
import Theorems.hex_81.hex_fb.Thm_reg_lang_epsilon
import Theorems.hex_02.hex_07.Thm_reg_lang_inter


set_option autoImplicit true
open Function Set Filter Stream'
open scoped Computability
open Classical
attribute [local implicit_reducible] Stream'
open Automata
attribute [local instance_reducible] DA.toNA
variable {A : Type}
namespace Automata
theorem _root_.solution [Inhabited A] {M : DA A} [Finite M.State] {acc : Set M.State} :
    RegLang (M.ChouekaLang acc) := by
  rw [choueka_lang_decomp_lemma] ; apply reg_lang_biUnion
  intro s _ ; apply reg_lang_concat
  · apply choueka_lang_reg_lemma_3
  · apply reg_lang_inter
    · apply choueka_lang_reg_lemma_4
    · apply reg_lang_compl ; apply reg_lang_concat
      · apply choueka_lang_reg_lemma_4
      · apply reg_lang_compl ; exact reg_lang_epsilon
end Automata
