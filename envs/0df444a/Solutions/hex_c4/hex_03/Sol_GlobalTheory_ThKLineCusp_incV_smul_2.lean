-- Prove2me | solution 2 for GlobalTheory.ThKLineCusp.incV_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:53.205041+00:00
-- url     : https://prove2.me/submissions/8afd9c37-fc58-40dc-9e24-84d2eca873c8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormYXNeZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_09.hex_f3.Thm_GlobalTheory_ThK_UnipDom_CoSkew_incV_smul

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
noncomputable section
open GlobalTheory GlobalTheory.ThKLineCusp
open GlobalTheory.ThKLiftCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {r s : ℕ} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {i₀ i₁ : ℕ}
theorem _root_.solution {n : ℕ} (a : E) (v : Fin n → E) : incV F (a • v) = inclR (F := F) (AF F) a • incV F v := by
  first
  | exact (GlobalTheory.ThK.UnipDom.CoSkew.incV_smul a v)
  | (intros; exact (GlobalTheory.ThK.UnipDom.CoSkew.incV_smul a v))
  | (apply GlobalTheory.ThK.UnipDom.CoSkew.incV_smul <;> first | assumption | infer_instance)
