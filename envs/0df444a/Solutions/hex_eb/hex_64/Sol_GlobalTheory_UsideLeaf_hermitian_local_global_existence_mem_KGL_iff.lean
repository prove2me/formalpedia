-- Prove2me | solution 1 for GlobalTheory.UsideLeaf.hermitian_local_global_existence.mem_KGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:19:11.613839+00:00
-- url     : https://prove2.me/submissions/68e9c563-7452-4c43-832b-ee1750dcdbf0

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_7a.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_LatticeStep
import Definitions.hex_f6.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_NormStep
import Definitions.hex_69.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_HermitianLocalGlobalExistence
import Theorems.hex_dc.hex_89.Thm_GlobalTheory_UsideLeaf_hermitian_local_global_existence_mem_intL_iff
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c4.hex_bb.Thm_GlobalTheory_Hk3_MinuscTop_mem_intL_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UsideLeaf GlobalTheory.UsideLeaf.hermitian_local_global_existence
namespace GlobalTheory.UsideLeaf.hermitian_local_global_existence
theorem _root_.solution {E : Type} [Field E] [NumberField E] (w : Pl E) {n : ℕ} (g : GL (Fin n) (w.adicCompletion E)) :
    g ∈ GlobalTheory.LFun.KGL w n ↔ (∀ i j, g.val i j ∈ intL (w.adicCompletion E)) ∧
      (∀ i j, (g⁻¹ : GL (Fin n) (w.adicCompletion E)).val i j ∈ intL (w.adicCompletion E)) := by
  constructor
  · rintro ⟨g0, rfl⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [mem_intL_iff]
      exact (g0.val i j).2
    · rw [← map_inv, mem_intL_iff]
      exact ((g0⁻¹).val i j).2
  · rintro ⟨h1, h2⟩
    let O := Ov E w
    have hO : ∀ x, x ∈ intL (w.adicCompletion E) → x ∈ O := fun x hx => (mem_intL_iff w x).1 hx
    let a : Matrix (Fin n) (Fin n) O := fun i j => ⟨g.val i j, hO _ (h1 i j)⟩
    let b : Matrix (Fin n) (Fin n) O := fun i j => ⟨(g⁻¹ : GL (Fin n) _).val i j, hO _ (h2 i j)⟩
    have hinj : Function.Injective (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O →+* _) :=
      fun x y hxy => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun hxy i) j)
    have ha : O.subtype.mapMatrix a = g.val := rfl
    have hb : O.subtype.mapMatrix b = (g⁻¹ : GL (Fin n) _).val := rfl
    have hab : a * b = 1 := hinj (by rw [map_mul, ha, hb, map_one]; exact g.mul_inv)
    have hba : b * a = 1 := hinj (by rw [map_mul, ha, hb, map_one]; exact g.inv_mul)
    refine ⟨⟨a, b, hab, hba⟩, ?_⟩
    ext i j
    rfl
end GlobalTheory.UsideLeaf.hermitian_local_global_existence
