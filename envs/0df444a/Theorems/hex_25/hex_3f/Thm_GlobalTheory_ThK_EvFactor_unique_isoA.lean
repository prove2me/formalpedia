-- Prove2me | Theorems.hex_25.hex_3f.Thm_GlobalTheory_ThK_EvFactor_unique_isoA
-- name    : GlobalTheory.ThK.EvFactor.unique_isoA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:35:17.132151+00:00
-- url     : https://prove2.me/theorems/253faab4-a3ff-51f6-9063-e382aa63057e
-- title:
--   Ev Factor: unique iso A
-- statement:
--   The Ev Factor construction uses the unique iso A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigAEigen.lean#L258-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigAEigen.lean#L258-L276

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelG
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_e7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlane
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_3e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceMemSpanPureTensorsStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedModelCompatibleStatement
import Definitions.hex_f8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedLagrangianDimStatement
import Definitions.hex_de.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelFunctionalEvalStatement
import Definitions.hex_4a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigAEigen
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.EvFactor.unique_isoA (hP : GlobalTheory.FunPr.Hypotheses₂) {B : Base F E} {n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ} {X : Spc F E n}
    {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {H : Plane E n n₁} {H' : Plane E d d₁} {M : Model σ X W}
    {M₁ : Model σ X₁ W₁} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s') (hM : M.IsGood B.ψ)
    (hH : H.IsAdapted σ B X X₁ j₀ j₁) (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) (hM₁ : M₁.IsGood B.ψ)
    {e e' : Fn F n d →ₗ[ℂ] Fn F n₁ d₁} (he : IsEv B M M₁ H.ι H'.ι (isoA H H') e)
    (he' : IsEv B M M₁ H.ι H'.ι (isoA H H') e') :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Ψ ∈ schA F (Fin n × Fin d), e' Ψ = c • e Ψ := by sorry
