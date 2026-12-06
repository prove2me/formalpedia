-- Prove2me | solution 2 for GlobalTheory.SplitDetCharF.cutDet_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:18.595481+00:00
-- url     : https://prove2.me/submissions/3ab068ca-219f-4efb-b12d-fb7a384b1f91

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_54.hex_82.Thm_GlobalTheory_SplitDetCharF_mul_det_sub_one
import Theorems.hex_56.hex_50.Thm_GlobalTheory_SplitDetCharF_cutDet_val
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.SplitDetCharF
theorem _root_.solution (ε : AEF F E) (h : ε * ε = ε) (g : GAF σ J)
    (hg : ∀ i j, ε * (mtF σ J g - 1) i j = 0) : cutDet σ J ε h g = 1 := by
  refine Units.ext ?_
  rw [cutDet_val, Units.val_one]
  linear_combination mul_det_sub_one ε _ hg
end GlobalTheory.SplitDetCharF
