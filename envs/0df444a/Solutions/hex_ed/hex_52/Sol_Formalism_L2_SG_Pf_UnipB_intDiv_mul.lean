-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.intDiv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:17:52.036154+00:00
-- url     : https://prove2.me/submissions/6a0aa0a4-67e3-4533-94a8-4d176657af42

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {E : Type*} [Field E] [NumberField E] [StarRing E]
variable {α β γ : Type*} [Fintype β]
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {c d : ℕ} {M : Matrix α β E} {N : Matrix β γ E} (hM : IntDiv c M) (hN : IntDiv d N) :
    IntDiv (c * d) (M * N) := by
  obtain ⟨A, hA, rfl⟩ := hM
  obtain ⟨B, hB, rfl⟩ := hN
  refine ⟨A * B, fun i k => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_induction _ (IsIntegral ℤ) (fun _ _ ha hb => ha.add hb) isIntegral_zero
      (fun j _ => (hA i j).mul (hB j k))
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
end Formalism.L2.SG.Pf.UnipB
