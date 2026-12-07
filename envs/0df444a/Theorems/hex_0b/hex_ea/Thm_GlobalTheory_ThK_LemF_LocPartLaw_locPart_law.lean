-- Prove2me | Theorems.hex_0b.hex_ea.Thm_GlobalTheory_ThK_LemF_LocPartLaw_locPart_law
-- name    : GlobalTheory.ThK.LemF.LocPartLaw.locPart_law
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:47:55.206247+00:00
-- url     : https://prove2.me/theorems/0bea4395-20ef-5f4f-bb0e-49f17eae95ec
-- title:
--   Loc Part Law: loc Part law
-- statement:
--   The Loc Part Law construction uses the loc Part law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartOperatorUnitaryCompatible.lean#L18-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalPartOperatorUnitaryCompatible.lean#L18-L94

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_57.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfTensEqOfNeZero
import Definitions.hex_49.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPartOperatorUnitaryCompatible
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.LocPartLaw
open scoped Classical

theorem GlobalTheory.ThK.LemF.LocPartLaw.locPart_law : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
    (M : Model σ X W) (M₁ : Model σ X₁ W₁), M.IsGood B.ψ → M₁.IsGood B.ψ →
    ∀ (e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁) ei ev, IsLocPart M M₁ e ei ev →
    ∀ (v : Pl F) (T : Fn F n d → Fn F n d) (T₁ : Fn F n₁ d₁ → Fn F n₁ d₁) (c : ℂ),
      (∀ Φ ∈ schA F (Fin n × Fin d), e (T Φ) = c • T₁ (e Φ)) →
      ∀ φ φ₁ ψ₁, φ ∈ SB (Fin n × Fin d → Fv F v) → φ₁ ∈ SB (Fin n × Fin d → Fv F v) → ψ₁ ∈ SB (Fin n₁ × Fin d₁ → Fv F v) →
        Acts (evFin F v) T φ φ₁ → Acts (evFin F v) T₁ (ev v φ) ψ₁ → ev v φ₁ = c • ψ₁ := by sorry
