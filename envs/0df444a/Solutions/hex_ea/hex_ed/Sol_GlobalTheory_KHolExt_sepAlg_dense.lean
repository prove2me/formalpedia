-- Prove2me | solution 1 for GlobalTheory.KHolExt.sepAlg_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:25.860655+00:00
-- url     : https://prove2.me/submissions/e1f17e87-bd2e-46bc-8cde-3bb40ea0878d

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_KHolExt_Hol_entry
import Theorems.hex_f4.hex_be.Thm_GlobalTheory_KHolExt_Hol_conjEntry
import Theorems.hex_1b.hex_7e.Thm_GlobalTheory_KHolExt_Sep_entry
import Theorems.hex_5e.hex_b3.Thm_GlobalTheory_KHolExt_Sep_conjEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.KHolExt
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.KHolExt
theorem _root_.solution (ε : Fin n → Bool) : (sepAlg ε).topologicalClosure = ⊤ := by
  refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
  intro x y hxy
  have hne : toMK x ≠ toMK y := fun h => hxy ((isEmb ε).injective h)
  obtain ⟨i, j, hij⟩ : ∃ i j, toMK x i j ≠ toMK y i j := by
    by_contra hcon
    push_neg at hcon
    exact hne (Matrix.ext hcon)
  have hmem : ent ε i j ∈ sepAlg ε := ⟨Sep.entry i j, Sep.conjEntry i j⟩
  exact ⟨_, ⟨ent ε i j, hmem, rfl⟩, hij⟩
end GlobalTheory.KHolExt
