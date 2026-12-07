-- Prove2me | solution 1 for GlobalTheory.T.line_stabilizer_orthogonal_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:31:31.424943+00:00
-- url     : https://prove2.me/submissions/95075754-e943-442b-bbd3-b4ed6dd963b4

import Mathlib
import Definitions.hex_d1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalAction
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineStabilizerOrthogonalActionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_da.hex_23.Thm_GlobalTheory_IwStabCoord_stab_iota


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n n₁ : ℕ) (X Y : Spc F E n) (X₁ : Spc F E n₁) (H : Plane E n n₁) (r s i₀ i₁ : ℕ), B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B (reS X Y) X₁ i₀ i₁ → ∀ p ∈ GlobalTheory.IwLine.lineStab σ X.J H.x, ∃ G : Matrix (Fin n₁) (Fin n₁) (AE F E), ∀ z : Fin n₁ → AE F E, ∃ a : AE F E, mat p *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (G *ᵥ z) + a • incV F H.x := by
  first | exact @GlobalTheory.IwStabCoord.stab_iota | exact GlobalTheory.IwStabCoord.stab_iota | (intros; apply GlobalTheory.IwStabCoord.stab_iota <;> assumption)
end _root_.GlobalTheory.T
