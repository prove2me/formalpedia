-- Prove2me | solution 1 for reg_lang_concat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T04:45:15.61605+00:00
-- url     : https://prove2.me/submissions/a055f58f-ebd9-4d7c-9195-3e6e0ecd449b

import Definitions.hex_ba.hex_ca.Def_AutomataTheory_Automata_Sum
import Definitions.hex_18.hex_2a.Def_AutomataTheory_Automata_Prod
import Definitions.hex_9d.hex_3b.Def_AutomataTheory_Automata_PSet
import Definitions.hex_9a.hex_e2.Def_AutomataTheory_Automata_Concat
import Definitions.hex_32.hex_7f.Def_AutomataTheory_Automata_Loop
import Definitions.hex_f0.hex_91.Def_AutomataTheory_Automata_Congr
import Definitions.hex_ef.hex_15.Def_AutomataTheory_Languages_RegLang
import Theorems.hex_93.hex_f1.Thm_reg_lang_concat_ne
import Theorems.hex_fe.hex_80.Thm_reg_lang_concat_e

set_option autoImplicit true
open Function Set Filter Sum Stream'
open scoped Computability
attribute [local implicit_reducible] Stream'
open Classical
variable {A : Type}
theorem _root_.solution [Inhabited A] {L0 L1 : Set (List A)}
    (h0 : RegLang L0) (h1 : RegLang L1) : RegLang (L0 * L1) := by
  rcases Classical.em ([] ∈ L1) with h_e | h_ne
  · exact reg_lang_concat_e h0 h1 h_e
  . exact reg_lang_concat_ne h0 h1 h_ne
