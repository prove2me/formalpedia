-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.CharExt.range_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:38:52.042345+00:00
-- url     : https://prove2.me/submissions/5314b5b0-ac75-441f-91d1-9ea2ebd1a6bc

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Theorems.hex_47.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_psi_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}
namespace GlobalTheory.CompanionTheory.Ar.BT.CharExt
theorem _root_.solution [FaithfulSMul R K] {A : Subalgebra R (T → R)} {d : R} (hd0 : d ≠ 0) (hd : ∀ f : T → R, d • f ∈ A) :
    LinearMap.range (psi (K := K) d hd) = dualOrder K A := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective R K
  have hdK : algebraMap R K d ≠ 0 := by simpa using hinj.ne hd0
  apply le_antisymm
  · rintro _ ⟨l, rfl⟩ f hf
    exact ⟨l ⟨f, hf⟩, (psi_pair hd0 hd l f hf).symm⟩
  · intro l hl
    choose L hL using fun f : A => hl f.1 f.2
    let L' : Module.Dual R A :=
      { toFun := L
        map_add' := fun a b => hinj (by
          simp [hL, add_mul, mul_add, Finset.sum_add_distrib])
        map_smul' := fun c a => hinj (by
          simp [hL, Finset.mul_sum, mul_left_comm]) }
    refine ⟨L', ?_⟩
    funext t
    simp only [psi, LinearMap.coe_mk, AddHom.coe_mk]
    change algebraMap R K (L _) / _ = _
    rw [hL]
    simp [Pi.single_apply, div_eq_iff hdK, apply_ite (algebraMap R K)]
end GlobalTheory.CompanionTheory.Ar.BT.CharExt
