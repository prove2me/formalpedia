-- Prove2me | solution 2 for GlobalTheory.ThK.UnipMat.fA_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:48:57.871555+00:00
-- url     : https://prove2.me/submissions/90e13c51-2c96-4338-9a85-1a22d3c5953f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Theorems.hex_6b.hex_e9.Thm_GlobalTheory_ThK_UnipDom_Additive_fA_smul_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a : AE F E) (v w : Fin n → AE F E) :
    fA σ J (a • v) w = a * fA σ J v w := by
  first
  | exact (GlobalTheory.ThK.UnipDom.Additive.fA_smul_left σ J a v w)
  | (intros; exact (GlobalTheory.ThK.UnipDom.Additive.fA_smul_left σ J a v w))
  | (apply GlobalTheory.ThK.UnipDom.Additive.fA_smul_left <;> first | assumption | infer_instance)
