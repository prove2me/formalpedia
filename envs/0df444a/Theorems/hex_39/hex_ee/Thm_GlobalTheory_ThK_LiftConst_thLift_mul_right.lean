-- Prove2me | Theorems.hex_39.hex_ee.Thm_GlobalTheory_ThK_LiftConst_thLift_mul_right
-- name    : GlobalTheory.ThK.LiftConst.thLift_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:03.977149+00:00
-- url     : https://prove2.me/theorems/39ee1174-ba93-554d-89ea-dee24ca3d917
-- title:
--   Lift Const: th Lift mul right
-- statement:
--   The Lift Const construction uses the th Lift mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftMulRight.lean#L26-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLiftMulRight.lean#L26-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_36.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMulRight
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftConst

theorem GlobalTheory.ThK.LiftConst.thLift_mul_right {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
    (om : Rep σ X W) (Ψ : (Fin n × Fin d → AF F) → ℂ) (μ : Measure (UA σ W.J)) (𝓕 : Set (UA σ W.J))
    (hμ : μ.IsHaarMeasure) (hμr : μ.IsMulRightInvariant) (h𝓕 : IsFundamentalDomain (ratU σ W.J) 𝓕 μ)
    (f : UA σ W.J → ℂ) (hf : ∀ γ ∈ ratU σ W.J, ∀ h, f (γ * h) = f h)
    (h₁ : UA σ W.J) (hθ : ∀ γ ∈ ratU σ W.J, ∀ g h,
      theta om (om (1, h₁⁻¹) Ψ) g (γ * h) = theta om (om (1, h₁⁻¹) Ψ) g h)
    (g : UA σ X.J) :
    thLift om Ψ μ 𝓕 (fun h => f (h * h₁)) g = thLift om (om (1, h₁⁻¹) Ψ) μ 𝓕 f g := by sorry
