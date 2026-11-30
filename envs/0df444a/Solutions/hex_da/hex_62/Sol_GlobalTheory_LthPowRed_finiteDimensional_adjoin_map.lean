-- Prove2me | solution 1 for GlobalTheory.LthPowRed.finiteDimensional_adjoin_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:46:47.366195+00:00
-- url     : https://prove2.me/submissions/5a7f1ac4-9c24-4ebb-88c9-93f3fddaaaee

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial
namespace GlobalTheory.LthPowRed
theorem _root_.solution {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra K L] [Algebra F L] [IsScalarTower F K L] (hKL : FiniteDimensional K L) (t : K)
    (ht : FiniteDimensional (IntermediateField.adjoin F {t}) K) :
    FiniteDimensional (IntermediateField.adjoin F {algebraMap K L t}) L := by
  set E := IntermediateField.adjoin F {t}
  set E' := IntermediateField.adjoin F {algebraMap K L t}
  have h1 : E.map (IsScalarTower.toAlgHom F K L) = E' := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  have hmem : ∀ e : E, algebraMap K L (e : K) ∈ E' := by
    intro e
    rw [← h1]
    exact ⟨e, e.2, rfl⟩
  let g : E →+* E' :=
    { toFun := fun e => ⟨algebraMap K L e, hmem e⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  letI : Algebra E E' := g.toAlgebra
  haveI : IsScalarTower E E' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.Finite E L := Module.Finite.trans K L
  exact Module.Finite.of_restrictScalars_finite E E' L
end GlobalTheory.LthPowRed
