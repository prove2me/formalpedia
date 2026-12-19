-- Prove2me | Theorems.hex_19.hex_f0.Thm_GlobalTheory_ThK_InfB_coneFun_mul_left
-- name    : GlobalTheory.ThK.InfB.coneFun_mul_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:50:26.442684+00:00
-- url     : https://prove2.me/theorems/19f08c65-0818-5da8-af93-1aac2b3b1b60
-- title:
--   Inf B: cone Fun mul left
-- statement:
--   The Inf B construction uses the cone Fun mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenTriples.lean#L16-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenTriples.lean#L16-L68

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_51.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorMulStatement
import Definitions.hex_7c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineScalarCharacterStatement
import Definitions.hex_5e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTriplePeriodIdentityCaseBStatement
import Definitions.hex_ad.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBSecondStatement
import Definitions.hex_29.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriples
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InfB

theorem GlobalTheory.ThK.InfB.coneFun_mul_left : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ μ : Measure (idelesAt E (evI F)), μ.IsHaarMeasure → ∀ l : SInf F (Fin b × Fin (a + b)) →L[ℂ] ℂ,
      (∀ g₀ ∈ UAt σ G₁.V' (evI F), ∀ f, l (locOpInf (om₁' (g₀, 1)) f) = l f) →
      ∀ f, ∀ p ∈ UAt σ G.V' (evI F), ∀ g ∈ UAt σ G.V' (evI F), ∀ t : (AE F E)ˣ,
        mat p *ᵥ incV F H.x = t.1 • incV F H.x →
        GlobalTheory.ThK.InfB.coneFun B G.M' om' ei' μ (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) l f (p * g) =
          (((absE F E t : ℝ) ^ (b + 1) : ℝ) : ℂ) *
            GlobalTheory.ThK.InfB.coneFun B G.M' om' ei' μ (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) l f g := by sorry
