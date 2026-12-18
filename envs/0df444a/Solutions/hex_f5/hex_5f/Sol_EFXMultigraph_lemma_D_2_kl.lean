-- Prove2me | solution 1 for EFXMultigraph.lemma_D_2_kl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:46.13157+00:00
-- url     : https://prove2.me/submissions/0b5d0584-db36-453e-afd7-8dfa2b2c3d50

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Theorems.hex_e7.hex_14.Thm_EFXMultigraph_theorem_3_4

set_option autoImplicit false

open Classical

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ i j l : Fin n, Resents U X l j ∧ WeakMostResents U X l i ∧
        (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j l) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => hA n m I hI⟩
