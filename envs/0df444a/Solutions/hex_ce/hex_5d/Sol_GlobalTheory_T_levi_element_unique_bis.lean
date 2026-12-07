-- Prove2me | solution 1 for GlobalTheory.T.levi_element_unique_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:59:03.669169+00:00
-- url     : https://prove2.me/submissions/eb3639a1-13e9-44d3-bd6a-34c4425f1f11

import Mathlib
import Definitions.hex_38.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueBisStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_LeviUniqueGen_levi_unique_gen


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → (reS X Y).IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ (t : (AE F E)ˣ) (h₁ : UA σ X₁.J) (h h' : UA σ X.J), IsLevi (W₁ := X₁) H t h₁ h → IsLevi (W₁ := X₁) H t h₁ h' → h = h' := by
  first | exact @GlobalTheory.LeviUniqueGen.levi_unique_gen | exact GlobalTheory.LeviUniqueGen.levi_unique_gen | (intros; apply GlobalTheory.LeviUniqueGen.levi_unique_gen <;> assumption)
end _root_.GlobalTheory.T
