-- Prove2me | Theorems.hex_3d.hex_5c.Thm_GlobalTheory_ThK_UnipDom_CoSkew_spans
-- name    : GlobalTheory.ThK.UnipDom.CoSkew.spans
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:39:48.278529+00:00
-- url     : https://prove2.me/theorems/3d5c5550-fdfd-5d88-a98b-e0fe007dc4d0
-- title:
--   Co Skew: spans
-- statement:
--   The Co Skew construction uses the spans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L129-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCentralCoordinateDetermined.lean#L129-L148

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnipDom.CoSkew.spans {σ : E →ₐ[F] E} {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁}
    {r s i₀ i₁ : ℕ} (hsk : W.IsSkew σ B r s) (had : H'.IsAdapted σ B W W₁ i₀ i₁) (v : Fin d → E) :
    ∃ (z : Fin d₁ → E) (a b : E), v = a • H'.x + H'.ι *ᵥ z + b • H'.y := by sorry
