-- Prove2me | solution 1 for GlobalTheory.JacquetLine.unipAug_le_jacKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:00:19.843626+00:00
-- url     : https://prove2.me/submissions/f4940fa0-f642-4f21-a15b-6df3627e4322

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JacquetLine
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.JacquetLine
theorem _root_.solution (om : Rep σ X W) (H' : Plane E d d₁) (v : Pl F) : unipAug om H' v ≤ jacKer om H' v :=
  le_sup_right
end GlobalTheory.JacquetLine
