-- Prove2me | solution 1 for GlobalTheory.MonBlock.cc_upG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:58:00.883412+00:00
-- url     : https://prove2.me/submissions/483a4c8c-b4b5-4860-9c22-9c35d04d1757

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_08.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdFactorialDiag
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_53.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypings

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open GlobalTheory GlobalTheory.MonBlock
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries GlobalTheory.MinorGerm
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ}
variable {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
namespace GlobalTheory.MonBlock
theorem _root_.solution (g : Fin 2) (F : MvPowerSeries (I g) C) :
    constantCoeff (upG g F) = constantCoeff F := by
  have h1 : rename (fun x : I g => (⟨g, x⟩ : WV I)) F = upG g F := rename_eq_subst _ F
  rw [← h1, constantCoeff_rename]
end GlobalTheory.MonBlock
