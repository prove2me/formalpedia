-- Prove2me | solution 1 for GlobalTheory.PlaneLeviAt.leviT_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:11:08.433435+00:00
-- url     : https://prove2.me/submissions/2e262ab1-e6ff-4ffb-9fab-b83d4a8806f3

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalTorusFactorization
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviAt
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ} {hd : d = d₁ + 2} {H' : Plane E d d₁}

theorem solution (σ : E →ₐ[F] E) (hu : IsUnit (sq hd H')) : leviT σ hd H' 1 (1 : Matrix (Fin d₁) (Fin d₁) (AE F E)) = 1 := by
  have hdg : dg σ (1 : (AE F E)ˣ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dg]
  have hblk : blkT σ (1 : (AE F E)ˣ) (1 : Matrix (Fin d₁) (Fin d₁) (AE F E)) = 1 := by
    rw [blkT, hdg, Matrix.fromBlocks_one]
  have hST : incM F (frame H') * incM F (coframe hd H') = 1 := by
    have hfc : frame H' * coframe hd H' = 1 := by
      have hM : frame H' = (PlaneLeviExt.sq hd H').submatrix id (num hd) := by ext i j; simp [PlaneLeviExt.sq]
      rw [hM]; ext i j
      simp only [coframe, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [← Equiv.sum_comp (num hd).symm]
      simpa [Matrix.mul_apply] using
        congr_fun (congr_fun (Matrix.mul_nonsing_inv (PlaneLeviExt.sq hd H')
          ((Matrix.isUnit_iff_isUnit_det _).mp hu)) i) j
    rw [show incM F (frame H') * incM F (coframe hd H') = incM F (frame H' * coframe hd H') by
      simp [incM, Matrix.map_mul], hfc]
    simp [incM, Matrix.map_one]
  rw [leviT, hblk, Matrix.mul_one, hST]
