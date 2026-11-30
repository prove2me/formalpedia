-- Prove2me | solution 1 for GlobalTheory.Dec.exists_isHaarSub_NW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:36:40.864939+00:00
-- url     : https://prove2.me/submissions/4b19e327-d380-469f-a6c4-fa7364997d25

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Theorems.hex_d7.hex_55.Thm_GlobalTheory_Dec_isHaarSub_map
import Theorems.hex_e9.hex_8b.Thm_GlobalTheory_Dec_isClosed_NW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec
namespace GlobalTheory.Dec
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ ν : Measure (UJ ε), IsHaarSub (NW ε W) ν := by
  have hN : IsClosed ((nwSub ε W : Subgroup (UJ ε)) : Set (UJ ε)) := by
    rw [coe_nwSub]
    exact isClosed_NW ε W
  have : LocallyCompactSpace (nwSub ε W) := hN.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have h := isHaarSub_map (nwSub ε W) hN (Measure.haar)
  rw [coe_nwSub] at h
  exact ⟨_, h⟩
end GlobalTheory.Dec
