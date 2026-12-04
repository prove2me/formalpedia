-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.IsPar.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:56:59.563597+00:00
-- url     : https://prove2.me/submissions/c237d3a5-61b0-48b4-814b-f385866e4495

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_33.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LeviEx
import Definitions.hex_89.hex_df.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldA
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Theorems.hex_40.hex_47.Thm_GlobalTheory_ThK_Dbl_isPar_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.ThK.Dbl
namespace IsPar
theorem _root_.solution {p : G2 σ Y} {t} (h : IsPar p t) : IsPar p⁻¹ t⁻¹ := by
  rw [isPar_iff] at *
  have : mat2 p⁻¹ * (mat2 p * dC n (AE F E)) * (t⁻¹).1 = mat2 p⁻¹ * dC n (AE F E) := by
    rw [h, Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← this, ← Matrix.mul_assoc, show mat2 p⁻¹ * mat2 p = 1 from p.1.inv_mul, Matrix.one_mul]
end IsPar
end GlobalTheory.ThK.Dbl
