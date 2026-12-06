-- Prove2me | solution 1 for GlobalTheory.ThK.HypPl.form_y_x
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:55:30.662149+00:00
-- url     : https://prove2.me/submissions/a73c1f77-ec1b-49f0-96a0-ab72efa93b03

import Mathlib
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAutSub
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_bd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsHypPl
import Theorems.hex_6e.hex_8b.Thm_GlobalTheory_ThK_HypPl_form_skew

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.HypPl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
namespace GlobalTheory.ThK.HypPl
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hH : IntV.IsHypPl σ Y Y₁ H) : form σ Y.J H.y H.x = -1 := by
  have h := form_skew σ Y.J hσ hH.2.2.2.2.2.2.1 H.y H.x
  rw [hH.2.2.2.1, map_one] at h
  linear_combination h
end GlobalTheory.ThK.HypPl
