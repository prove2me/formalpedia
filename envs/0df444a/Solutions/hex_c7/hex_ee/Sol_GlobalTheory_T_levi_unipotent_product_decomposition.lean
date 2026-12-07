-- Prove2me | solution 1 for GlobalTheory.T.levi_unipotent_product_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:05.015819+00:00
-- url     : https://prove2.me/submissions/5e8e8aa4-8350-4adf-83a4-cc810d7ca90f

import Mathlib
import Definitions.hex_b6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentProductDecomposition
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentProductDecompositionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_2d.hex_d9.Thm_GlobalTheory_LeviComm_levi_comm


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    X.IsHerm σ B r s → X₁.IsHerm σ B r₁ s₁ → H.IsAdapted σ B X X₁ i₀ i₁ →
    ∀ (t : (AE F E)ˣ) (a : UA σ X.J) (g₀ : UA σ X₁.J) (g' : UA σ X.J),
    IsLevi (W₁ := X₁) H t 1 a → IsLevi H 1 g₀ g' → a * g' = g' * a := by
  first | exact @GlobalTheory.LeviComm.levi_comm | exact GlobalTheory.LeviComm.levi_comm | (intros; apply GlobalTheory.LeviComm.levi_comm <;> assumption)
end _root_.GlobalTheory.T
