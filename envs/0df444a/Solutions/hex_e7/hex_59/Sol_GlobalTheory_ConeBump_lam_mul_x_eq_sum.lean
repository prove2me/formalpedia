-- Prove2me | solution 1 for GlobalTheory.ConeBump.lam_mul_x_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:06.367876+00:00
-- url     : https://prove2.me/submissions/9cda9c31-efec-4718-8411-b3421dbe5fc1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_c4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompact
import Definitions.hex_fd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolume
import Theorems.hex_c1.hex_69.Thm_GlobalTheory_ConeBump_disp_add_x
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeBump
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ConeBump
theorem _root_.solution {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (v : Pl F) (x₀ : Fin n → E)
    (k : UA σ J) (l : (AE F E)ˣ) (i₀ : Fin n) :
    compFin F E v (l : AE F E) * compFin F E v (incV F x₀ i₀) =
      ∑ j, compFin F E v (mat k i₀ j) * (compFin F E v (incV F x₀ j) + disp v x₀ k l j) := by
  have h1 : mat k *ᵥ (mat k⁻¹ *ᵥ incV F x₀) = incV F x₀ := by
    rw [Matrix.mulVec_mulVec, show mat k * mat k⁻¹ = 1 from Units.mul_inv k.1, Matrix.one_mulVec]
  have hx : incV F x₀ i₀ = ∑ j, mat k i₀ j * (mat k⁻¹ *ᵥ incV F x₀) j := by
    conv_lhs => rw [← h1]
    rfl
  rw [hx, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, add_comm (compFin F E v (incV F x₀ j)), disp_add_x]
  ring
end GlobalTheory.ConeBump
