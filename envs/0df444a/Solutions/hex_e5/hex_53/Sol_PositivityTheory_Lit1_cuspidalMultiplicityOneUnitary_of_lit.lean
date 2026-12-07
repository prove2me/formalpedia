-- Prove2me | solution 1 for PositivityTheory.Lit1.cuspidalMultiplicityOneUnitary_of_lit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:37.17946+00:00
-- url     : https://prove2.me/submissions/32f14071-3ceb-431d-9422-57346655ba33

import Mathlib
import Definitions.hex_bd.hex_f4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CuspidalMultiplicityOne_CuspidalMultiplicityOneLit
import Definitions.hex_48.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfUnitary
import Definitions.hex_10.hex_b8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CuspidalMultiplicityOne_Bridge
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep
open PositivityTheory PositivityTheory.Lit1
namespace PositivityTheory.Lit1
theorem _root_.solution (h : CuspidalMultiplicityOneLit) :
    GlobalTheory.Published.CuspidalMultiplicityOneUnitary := by
  intro E _ _ _ a ha π π' hu _ e
  have hiso : CuspSub.Iso π π' := Quotient.exact (s := CuspSub.setoid E a) e
  have h1 : π ∈ {π'' : CuspSub E a | π''.Iso π} := (CuspSub.setoid E a).iseqv.refl π
  have h2 : π' ∈ {π'' : CuspSub E a | π''.Iso π} := (CuspSub.setoid E a).iseqv.symm hiso
  rw [h E a ha π hu h1 h2]
end PositivityTheory.Lit1
