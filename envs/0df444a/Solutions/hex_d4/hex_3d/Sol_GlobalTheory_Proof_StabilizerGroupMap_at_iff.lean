-- Prove2me | solution 1 for GlobalTheory.Proof.StabilizerGroupMap.at_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:43:47.826354+00:00
-- url     : https://prove2.me/submissions/080fc83b-3926-4025-8c19-c1cca06614c2

import Mathlib
import Definitions.hex_5f.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ColumnStabiliser
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerGroupMap
import Theorems.hex_e5.hex_ad.Thm_GlobalTheory_Proof_StabilizerGroupMap_stabGroup_eq_bot_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.StabilizerGroupMap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.Proof.StabilizerGroupMap
theorem _root_.solution (D : D7) (Lv : LevelData D) (u : D.what₂.Word) :
    (GBig D → (∀ i : Fin 2, SplitsF D (D.host.g i)) →
      ∀ y ∈ GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.GAf D, GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.stabGroup D Lv u y = ⊥) ↔
      GlobalTheory.IndefiniteRowSideFullHecke.ColumnStabiliser.ColStabTrivialAt D Lv u := by
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact ⟨fun h y => (stabGroup_eq_bot_iff D Lv u y).1 (h y.1 y.2),
    fun h y hy => (stabGroup_eq_bot_iff D Lv u ⟨y, hy⟩).2 (h ⟨y, hy⟩)⟩
end GlobalTheory.Proof.StabilizerGroupMap
