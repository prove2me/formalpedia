-- Prove2me | solution 1 for GlobalTheory.IwEmb.Q_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:59:29.153719+00:00
-- url     : https://prove2.me/submissions/1d684b45-f58e-464b-a482-d9f701bf28ce

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_1c.hex_6c.Thm_GlobalTheory_IwEmb_frame_inverse_mulVec_x

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem
variable {A : Type} [CommRing A] {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A}
  {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}
namespace GlobalTheory.IwEmb
theorem _root_.solution (hQP : Q * frame x y ι = 1) (v : Fin (b + 2) → A) (a : A) :
    Q *ᵥ (v + a • x) = Q *ᵥ v + a • Pi.single (Sum.inr 0) 1 := by
  rw [mulVec_add, mulVec_smul, frame_inverse_mulVec_x hQP]
end GlobalTheory.IwEmb
