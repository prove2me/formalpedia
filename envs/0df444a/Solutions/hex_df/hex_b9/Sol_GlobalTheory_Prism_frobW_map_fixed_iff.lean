-- Prove2me | solution 1 for GlobalTheory.Prism.frobW_map_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:29:34.176607+00:00
-- url     : https://prove2.me/submissions/34d0e49a-5181-4648-aec8-fc10419f1a82

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_7a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InvertibleSpanSingleton
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Theorems.hex_8a.hex_3c.Thm_GlobalTheory_Prism_frobW_fixed_iff
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Prism
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.Prism
theorem _root_.solution {T : Type} [AddCommGroup T] [Module ℤ_[l] T] [Module.Free ℤ_[l] T]
    [Module.Finite ℤ_[l] T] (y : WCb l ⊗[ℤ_[l]] T) :
    TensorProduct.map (frobW l).toLinearMap LinearMap.id y = y ↔ ∃ t : T, y = (1 : WCb l) ⊗ₜ[ℤ_[l]] t := by
  refine ⟨fun h => ?_, fun ⟨t, ht⟩ => by
    rw [ht, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]⟩
  let b := Module.Free.chooseBasis ℤ_[l] T
  have key : ∀ (y : WCb l ⊗[ℤ_[l]] T) i, (b.baseChange (WCb l)).repr
      (TensorProduct.map (frobW l).toLinearMap LinearMap.id y) i =
        frobW l ((b.baseChange (WCb l)).repr y i) := fun y i => by
    induction y with
    | zero => rw [map_zero, map_zero, Finsupp.zero_apply, map_zero]
    | tmul a t =>
      rw [TensorProduct.map_tmul, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul,
        map_smul, AlgHom.toLinearMap_apply, LinearMap.id_apply]
    | add y z hy hz => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, map_add, hy, hz]
  have h1 : ∀ i, ∃ z : ℤ_[l], (b.baseChange (WCb l)).repr y i = algebraMap ℤ_[l] (WCb l) z := fun i =>
    (frobW_fixed_iff _).1 (by rw [← key, h])
  choose z hz using h1
  refine ⟨b.equivFun.symm z, (b.baseChange (WCb l)).repr.injective (Finsupp.ext fun i => ?_)⟩
  rw [hz, Module.Basis.baseChange_repr_tmul, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply,
    Algebra.algebraMap_eq_smul_one]
end GlobalTheory.Prism
