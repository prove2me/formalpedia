-- Prove2me | solution 1 for LefebvreVariations.nontrivial_moves_ordinal_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @teargosling
-- created : 2026-11-27T09:31:58.265362+00:00
-- url     : https://prove2.me/submissions/39149223-29bd-4b66-bb38-2e99b4413b48

import Mathlib.ModelTheory.Semantics
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Theorems.hex_b0.hex_79.Thm_KunenZF_nontrivial_moves_ordinal_nonempty

set_option autoImplicit false

universe u

open FirstOrder FirstOrder.Language

theorem solution {M : Type u} [KunenZF.setLangJ.Structure M] [Nonempty M] :
    ¬ (M ⊨ (KunenZF.reinhardtTheory ∪ {KunenZF.SFormulaJ.closeJ KunenZF.fixesOrdinalsFormula})) :=
  KunenZF.nontrivial_moves_ordinal_nonempty
