-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.Tensorial.sgn_erase_of_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:50.621211+00:00
-- url     : https://prove2.me/submissions/b2faa0c7-3949-4c5a-bda7-618333029d95

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
namespace GlobalTheory.TorsionForm.Pullback.Tensorial
theorem _root_.solution {m : ℕ} {i j : Fin m} (S : Finset (Fin m)) (h : i < j) :
    sgn i (S.erase j) = sgn i S := by
  unfold sgn; congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hx'⟩; exact ⟨hx, hx'⟩
  · rintro ⟨hx, hx'⟩; exact ⟨⟨(hx'.trans h).ne, hx⟩, hx'⟩
end GlobalTheory.TorsionForm.Pullback.Tensorial
