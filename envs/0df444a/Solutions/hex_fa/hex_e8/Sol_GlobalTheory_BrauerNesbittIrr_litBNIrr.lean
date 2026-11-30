-- Prove2me | solution 1 for GlobalTheory.BrauerNesbittIrr.litBNIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:53:05.170925+00:00
-- url     : https://prove2.me/submissions/bb30744a-e83f-4506-81aa-0167911c02fb

import Mathlib
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEq
import Definitions.hex_b7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrredOfCharpolyEq
import Theorems.hex_2b.hex_51.Thm_GlobalTheory_BrauerNesbittIrr_irred_of_charpoly_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
noncomputable section
open GlobalTheory GlobalTheory.BrauerNesbittIrr
open Matrix
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}
namespace GlobalTheory.BrauerNesbittIrr
theorem _root_.solution (Γ : Type) [Group Γ] : LitBNIrr Γ := by
  intro ℓ _ a ρ ρ' hc h' W hW
  exact irred_of_charpoly_eq ρ ρ' hc (fun W hW => h' W fun g _ x hx => hW g x hx) W
    (fun g x hx => hW g (Subgroup.mem_top g) x hx)
end GlobalTheory.BrauerNesbittIrr
