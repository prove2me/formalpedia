-- Prove2me | solution 1 for GlobalTheory.EisMidHt.LowBd.normInf_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:29:47.961496+00:00
-- url     : https://prove2.me/submissions/70f63b8b-a72f-40c3-891b-332e6e1efbbd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProductStatement
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHeightUniformLowerBound
import Theorems.hex_2b.hex_cd.Thm_GlobalTheory_EisMidHt_LowBd_sq_le_of_left_inv
import Theorems.hex_88.hex_81.Thm_GlobalTheory_EisMidHt_LowBd_normInf_adVec_eq
import Theorems.hex_47.hex_46.Thm_GlobalTheory_EisMidHt_LowBd_place_norm_eq
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisMidHt GlobalTheory.EisMidHt.LowBd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.EisMidHt.LowBd
theorem _root_.solution (h : IsCMExt F E σ) (a : GL (Fin n) (AF F ⊗[F] E)) (w : InfinitePlace F) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (y : Fin n → E) (i : Fin n),
      κ * w (Algebra.norm F (y i)) ≤ normInf a w (fun j => compInf F E w (adVec F y j)) := by
  obtain ⟨τ⟩ : Nonempty (EmbOver E w) := inferInstance
  set b : GL (Fin n) (w.Completion ⊗[F] E) := (Formalism.UG.bc (compInf F E w) a)⁻¹ with hb
  obtain ⟨C, hC, hCb⟩ := sq_le_of_left_inv (b.1.map (infEmb τ)) ((b⁻¹ : GL (Fin n) _).1.map (infEmb τ)) (by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)])
  refine ⟨C⁻¹, inv_pos.2 hC, fun y i => ?_⟩
  rw [normInf_adVec_eq h a w τ y, place_norm_eq h τ, inv_mul_le_iff₀ hC]
  exact hCb (fun k => τ.1 (y k)) i
end GlobalTheory.EisMidHt.LowBd
