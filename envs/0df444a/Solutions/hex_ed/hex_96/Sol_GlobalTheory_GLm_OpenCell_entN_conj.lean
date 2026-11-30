-- Prove2me | solution 1 for GlobalTheory.GLm.OpenCell.entN_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:50:52.720516+00:00
-- url     : https://prove2.me/submissions/c9b636ca-09be-4e8f-ae8a-4a47aa87933f

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
import Theorems.hex_b9.hex_2e.Thm_GlobalTheory_GLm_OpenCell_entN_lt
import Theorems.hex_5a.hex_bd.Thm_GlobalTheory_GLm_OpenCell_entN_fin
import Theorems.hex_25.hex_22.Thm_GlobalTheory_GLm_OpenCell_conj_pm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a)
include hσ
namespace GlobalTheory.GLm.OpenCell
theorem _root_.solution (x : Gn g (a + b)) {i j : ℕ} (hi : i < a + b) (hj : j < a + b) :
    entN (((pm g σ)⁻¹ * x * pm g σ : Gn g (a + b)) : Mt g (a + b)) i j =
      entN (x : Mt g (a + b)) (if i < a then b + i else i - a) (if j < a then b + j else j - a) := by
  rw [entN_lt _ hi hj, conj_pm, ← entN_fin (x : Mt g (a + b)), hσ, hσ]
end GlobalTheory.GLm.OpenCell
