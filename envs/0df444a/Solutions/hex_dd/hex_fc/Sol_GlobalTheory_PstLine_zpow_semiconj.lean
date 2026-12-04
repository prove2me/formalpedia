-- Prove2me | solution 1 for GlobalTheory.PstLine.zpow_semiconj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:49:08.194411+00:00
-- url     : https://prove2.me/submissions/3c480f73-45b7-4495-bef6-6fb5e654acdf

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
namespace GlobalTheory.PstLine
theorem _root_.solution {R R' A B : Type} [Field R] [Field R'] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R' B] (u : (End R A)ˣ) (u' : (End R' B)ˣ) (d : A →+ B)
    (h : ∀ x, d ((u : End R A) x) = (u' : End R' B) (d x)) (n : ℤ) (x : A) :
    d (((u ^ n : (End R A)ˣ) : End R A) x) = ((u' ^ n : (End R' B)ˣ) : End R' B) (d x) := by
  have hinv : ∀ y, d (((u⁻¹ : (End R A)ˣ) : End R A) y) = ((u'⁻¹ : (End R' B)ˣ) : End R' B) (d y) := by
    intro y
    have e1 : (u : End R A) (((u⁻¹ : (End R A)ˣ) : End R A) y) = y := LinearMap.congr_fun (Units.mul_inv u) y
    have e2 := h (((u⁻¹ : (End R A)ˣ) : End R A) y)
    rw [e1] at e2
    rw [e2, ← End.mul_apply, Units.inv_mul, End.one_apply]
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul, End.mul_apply, End.mul_apply, ih, h]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul, End.mul_apply, End.mul_apply, ih, hinv]
end GlobalTheory.PstLine
