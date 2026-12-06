-- Prove2me | solution 1 for GlobalTheory.PropZCore.unitAt_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:44.022258+00:00
-- url     : https://prove2.me/submissions/0bb48a88-1092-4fed-a63d-af327ed73e74

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_a7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePointStatement
import Definitions.hex_16.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSectionUnitStalkStatement
import Definitions.hex_11.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSectionExtendsOverFibre
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.PropZCore
namespace GlobalTheory.PropZCore
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] {x : X} {g : X.functionField} (h : UnitAt x g)
    (n : ℤ) : UnitAt x (g ^ n) := by
  have hp : ∀ m : ℕ, UnitAt x (g ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact unitAt_one x
    | succ m ih => rw [pow_succ]; exact ih.mul h
  rcases n with m | m
  · rw [Int.ofNat_eq_coe, zpow_natCast]; exact hp m
  · rw [zpow_negSucc]; exact (hp _).inv
end GlobalTheory.PropZCore
