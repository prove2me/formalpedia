-- Prove2me | solution 1 for EFXMultigraph.lemma_G_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:41.826409+00:00
-- url     : https://prove2.me/submissions/201bfd34-a77e-4a91-9127-9cc77b2476d3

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
      IsHeightOne U X ∧ ∃ s t k : Fin n, IsSupportPair U X s t ∧ (∀ y, ¬ Resents U X s y) ∧
        (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
        ∀ j, Possesses I.graph X k j (U.a k j) →
          I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j) := by
  obtain ⟨A, p, hA⟩ := theorem_3_4.2
  exact ⟨fun n m Γ _ _ _ => A n m Γ, p, fun n m I U X hI _ => hA n m I hI⟩
