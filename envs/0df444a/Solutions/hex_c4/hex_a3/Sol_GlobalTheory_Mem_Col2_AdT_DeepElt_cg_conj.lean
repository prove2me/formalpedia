-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.DeepElt.cg_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:04:04.463192+00:00
-- url     : https://prove2.me/submissions/bdf6fc84-43dd-4a15-929a-f02bdd6d77df

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_30.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSidedStatement
import Definitions.hex_2c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicSupportedAtBadPrimePlaceStatement
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismCongruentNearFrameReading
import Definitions.hex_53.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismsNearSameAdelicCongruent
import Definitions.hex_42.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFramesCongruentOneOfSameBadPlaceComponents
import Definitions.hex_de.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DeepElementConjRationalAtBadPrime
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.DeepElt
open WithZero
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.Mem.Col2.AdT.DeepElt
theorem _root_.solution {N : ℕ} (G : GL (Fin n) K) (hG : ∀ r s, Valued.v ((G : Matrix (Fin n) (Fin n) K) r s) ≤ 1)
    (hGi : ∀ r s, Valued.v (((G⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) r s) ≤ 1)
    {X : GL (Fin n) K} (hX : Cg N X) : Cg N (G⁻¹ * X * G) := by
  intro r s
  have hinv : ((G⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (G : Matrix (Fin n) (Fin n) K) = 1 := Units.inv_mul G
  have e : ((G⁻¹ * X * G : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1 =
      ((G⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((X : Matrix (Fin n) (Fin n) K) - 1) * (G : Matrix (Fin n) (Fin n) K) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv, Units.val_mul, Units.val_mul]
  have hin : ∀ m, Valued.v ((((G⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((X : Matrix (Fin n) (Fin n) K) - 1)) r m) ≤
      exp (-(N : ℤ)) := fun m => by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    calc _ ≤ 1 * exp (-(N : ℤ)) := mul_le_mul' (hGi r l) (hX l m)
      _ = _ := one_mul _
  rw [e, Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun m _ => ?_
  rw [map_mul]
  calc _ ≤ exp (-(N : ℤ)) * 1 := mul_le_mul' (hin m) (hG m s)
    _ = _ := mul_one _
end GlobalTheory.Mem.Col2.AdT.DeepElt
