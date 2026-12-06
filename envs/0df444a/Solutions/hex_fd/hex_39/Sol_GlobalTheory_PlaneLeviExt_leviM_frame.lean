-- Prove2me | solution 1 for GlobalTheory.PlaneLeviExt.leviM_frame
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T01:51:14.019532+00:00
-- url     : https://prove2.me/submissions/fc513f6c-017b-47bc-bc6b-9ba3b6cbc9e3

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ}
variable {hd : d = d₁ + 2} {H' : Plane E d d₁}

theorem solution (hu : IsUnit (sq hd H')) (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) :
    leviM hd H' g * incM F (frame H') = incM F (frame H') * blk g := by
  have hTS : incM F (coframe hd H') * incM F (frame H') = 1 := by
    have hcf : coframe hd H' * frame H' = 1 := by
      have hM : frame H' = (PlaneLeviExt.sq hd H').submatrix id (num hd) := by ext i j; simp [PlaneLeviExt.sq]
      rw [hM]; ext i j
      simp only [coframe, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have h1 := congr_fun (congr_fun (Matrix.nonsing_inv_mul (PlaneLeviExt.sq hd H')
        ((Matrix.isUnit_iff_isUnit_det _).mp hu)) (num hd i)) (num hd j)
      simpa [Matrix.mul_apply, Matrix.one_apply, (num hd).injective.eq_iff] using h1
    rw [show incM F (coframe hd H') * incM F (frame H') = incM F (coframe hd H' * frame H') by
      simp [incM, Matrix.map_mul], hcf]
    simp [incM, Matrix.map_one]
  simp only [leviM, Matrix.mul_assoc, hTS, Matrix.mul_one]
