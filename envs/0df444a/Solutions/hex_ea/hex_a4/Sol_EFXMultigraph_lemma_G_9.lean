-- Prove2me | solution 1 for EFXMultigraph.lemma_G_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:43.733628+00:00
-- url     : https://prove2.me/submissions/6c66590b-1c3f-4c78-a615-086d1537b9f1

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_e7.hex_14.Thm_EFXMultigraph_theorem_3_4

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution :
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨ ∃ k u v : Fin n, FP1and3to8 U Y k u v ∧ FP9 U Y) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => ⟨Or.inl (hA n m I hI).1, (hA n m I hI).2⟩⟩
