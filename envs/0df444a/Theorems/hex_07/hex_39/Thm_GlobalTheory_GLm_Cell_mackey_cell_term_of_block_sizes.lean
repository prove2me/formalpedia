-- Prove2me | Theorems.hex_07.hex_39.Thm_GlobalTheory_GLm_Cell_mackey_cell_term_of_block_sizes
-- name    : GlobalTheory.GLm.Cell.mackey_cell_term_of_block_sizes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:12:11.284866+00:00
-- url     : https://prove2.me/theorems/07396d68-5d9b-52e7-b866-e38dd55d8e8f
-- title:
--   Cell: mackey cell term of block sizes
-- statement:
--   The Cell construction uses the mackey cell term of block sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L391-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MackeyCellTermOfBlockSizes.lean#L391-L403

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
set_option synthInstance.maxSize 2000

theorem GlobalTheory.GLm.Cell.mackey_cell_term_of_block_sizes (a b c d n i q r s : ℕ) (ha : a = i + r) (hb : b = q + s) (hc : c = i + q) (hd : d = r + s)
    (hn : n = c + d) (Λ : Gn g c → Gn g d → ℂ) (Φ : Gn g a → Gn g b → ℂ) :
    ((Finset.univ.filter fun x : Gn g n => InPar c (x : Mt g n) ∧ InPar a (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n)).card : ℂ)⁻¹ * (∑ x : Gn g n, if InPar c (x : Mt g n) ∧ InPar a (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n) then Λ (toG (tl c (x : Mt g n))) (toG (br c d (x : Mt g n))) * Φ (toG (tl a (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n))) (toG (br a b (((wI g a c i n)⁻¹ * x * wI g a c i n : Gn g n) : Mt g n))) else 0) = mean (fun y : (Gn g i × Gn g r) × (Gn g q × Gn g s) => res i q (fun z => res r s (Λ z) y.1.2 y.2.2) y.1.1 y.2.1 * res i r (fun x => res q s (Φ x) y.2.1 y.2.2) y.1.1 y.1.2) := by sorry
