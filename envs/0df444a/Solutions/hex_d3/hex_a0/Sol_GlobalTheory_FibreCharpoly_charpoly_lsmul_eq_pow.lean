-- Prove2me | solution 1 for GlobalTheory.FibreCharpoly.charpoly_lsmul_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:02:15.960493+00:00
-- url     : https://prove2.me/submissions/53d5ea17-37ef-48c4-8605-cdf9ad1ae5aa

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Theorems.hex_84.hex_75.Thm_GlobalTheory_FibreCharpoly_charpoly_blockDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FibreCharpoly
namespace GlobalTheory.FibreCharpoly
theorem _root_.solution (Λ O T : Type) [CommRing Λ] [CommRing O] [Algebra Λ O]
    [Module.Free Λ O] [Module.Finite Λ O] [AddCommGroup T] [Module Λ T] [Module O T]
    [IsScalarTower Λ O T] [Module.Free Λ T] [Module.Finite Λ T] {N : ℕ}
    (b : Module.Basis (Fin N) O T) (a : O) :
    LinearMap.charpoly (Algebra.lsmul Λ Λ T a) =
      (LinearMap.charpoly (LinearMap.mulLeft Λ a)) ^ N := by
  classical
  let c := Module.Free.chooseBasis Λ O
  rw [← LinearMap.charpoly_toMatrix _ (c.smulTower b),
    ← LinearMap.charpoly_toMatrix (LinearMap.mulLeft Λ a) c]
  have hM : LinearMap.toMatrix (c.smulTower b) (c.smulTower b) (Algebra.lsmul Λ Λ T a) =
      Matrix.blockDiagonal (fun _ => LinearMap.toMatrix c c (LinearMap.mulLeft Λ a)) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [LinearMap.toMatrix_apply, Module.Basis.smulTower_apply, Module.Basis.smulTower_repr,
      Matrix.blockDiagonal_apply, Algebra.lsmul_coe, smul_smul, Module.Basis.repr_smul,
      Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_apply, LinearMap.mulLeft_apply,
      smul_eq_mul, mul_one]
    split_ifs with h1 h2 h2 <;> simp_all
  rw [hM, charpoly_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end GlobalTheory.FibreCharpoly
