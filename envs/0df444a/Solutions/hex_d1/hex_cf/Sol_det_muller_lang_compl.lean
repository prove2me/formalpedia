-- Prove2me | solution 1 for det_muller_lang_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T04:53:54.247451+00:00
-- url     : https://prove2.me/submissions/d6e51c18-cd90-4377-a870-35775be08cf8

import Definitions.hex_39.hex_50.Def_AutomataTheory_Automata_DetConcat
import Definitions.hex_8f.hex_0e.Def_AutomataTheory_Automata_DetProd
import Definitions.hex_4c.hex_90.Def_AutomataTheory_Languages_OmegaRegLang
import Definitions.hex_c8.hex_f4.Def_AutomataTheory_Languages_DetMullerLang
import Theorems.hex_be.hex_4d.Thm_Automata_det_muller_accept_compl


set_option autoImplicit true
open Function Set Stream'
open scoped Computability
attribute [local implicit_reducible] Stream'
attribute [local instance_reducible] Automata.DA.toNA Automata.DA.Prod
variable {A : Type}
theorem _root_.solution {L : Set (Stream' A)}
    (h : DetMullerLang L) : DetMullerLang Lᶜ := by
  obtain ⟨M, accSet, h_fin, rfl⟩ := h
  use M, accSetᶜ ; constructor
  · exact h_fin
  · ext as ; simp +instances [Automata.det_muller_accept_compl]
