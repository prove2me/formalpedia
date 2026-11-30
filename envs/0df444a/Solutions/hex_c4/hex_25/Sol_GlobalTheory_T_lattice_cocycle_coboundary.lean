-- Prove2me | solution 1 for GlobalTheory.T.lattice_cocycle_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:29:03.198282+00:00
-- url     : https://prove2.me/submissions/8d029474-03a9-4f70-97b2-9e19f1db3c7e

import Mathlib
import Definitions.hex_cd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleCoboundary
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleCoboundaryStatement
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_symm_int_cocycle_stdLat_coboundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (c : Fl g → Fl g → ℤ), (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, c l l' = c l' l) → (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ l'' ∈ stdLat g, c l l' + c (l + l') l'' = c l (l' + l'') + c l' l'') → ∃ a : Fl g → ℤ, ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, c l l' = a (l + l') - a l - a l' := by
  first | exact @GlobalTheory.symm_int_cocycle_stdLat_coboundary | exact GlobalTheory.symm_int_cocycle_stdLat_coboundary | (intros; apply GlobalTheory.symm_int_cocycle_stdLat_coboundary <;> assumption)
end _root_.GlobalTheory.T
