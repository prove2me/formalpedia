-- Prove2me | solution 1 for GlobalTheory.FrameModel.mem_modelLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:35:46.162136+00:00
-- url     : https://prove2.me/submissions/0f715d07-c5fe-4d95-ae6e-53aa937bb641

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Theorems.hex_16.hex_92.Thm_GlobalTheory_FrameModel_mem_span_valuationSubring_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {S : Type} {h N : ℕ}
    (Φ : (Fin h → C) ≃ₗ[C] (S → Fin N → C)) (L : Submodule O (Fin h → O)) (w : S → Fin N → C) :
    w ∈ modelLattice v Φ L ↔ ∃ t ∈ L, Φ (incl C h t) = w := by
  unfold modelLattice
  rw [mem_span_valuationSubring_iff v hv]
  have : (fun t => Φ (incl C h t)) '' (L : Set (Fin h → O)) =
      (L.map ((Φ.toLinearMap.restrictScalars O) ∘ₗ incl C h) : Set (S → Fin N → C)) := by
    rw [Submodule.map_coe]; rfl
  rw [this, Submodule.span_eq, Submodule.mem_map]
  rfl
end GlobalTheory.FrameModel
