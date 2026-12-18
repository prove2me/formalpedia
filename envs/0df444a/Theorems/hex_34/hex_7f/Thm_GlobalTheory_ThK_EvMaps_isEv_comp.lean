-- Prove2me | Theorems.hex_34.hex_7f.Thm_GlobalTheory_ThK_EvMaps_isEv_comp
-- name    : GlobalTheory.ThK.EvMaps.isEv_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:25:34.761765+00:00
-- url     : https://prove2.me/theorems/347f6418-2df3-5f80-99be-3bb13f444110
-- title:
--   Ev Maps: is Ev comp
-- statement:
--   The Ev Maps construction uses the is Ev comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaEvaluationZeroCone.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaEvaluationZeroCone.lean#L28-L59

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenIntertwinerModelsStatement
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelSkewPlaneStatement
import Definitions.hex_1f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelTwoPlanesStatement
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTwoPlanesStatement
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroCone
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvMaps
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.EvMaps.isEv_comp {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
    {M Ma : Model σ X W} {M₁ : Model σ X₁ W₁} {ι : Matrix (Fin n) (Fin n₁) E} {ι' : Matrix (Fin d) (Fin d₁) E}
    {I : Set (Matrix (Fin n) (Fin d) (AE F E))} {e₁ : Fn F n d →ₗ[ℂ] Fn F n d} {e₂ : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
    (h₁ : IsEv B M Ma 1 1 ∅ e₁) (ei₁ : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n × Fin d))
    (ev₁ : ∀ v : Pl F, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n × Fin d → Fv F v) → ℂ)
    (hs : Function.Surjective ei₁) (hv₁ : ∀ v, ev₁ v (M.vac v) = Ma.vac v ∧ (SB _).map (ev₁ v) = SB _)
    (hl₁ : ∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = M.vac v) → e₁ (pure f φ) = pure (ei₁ f) fun v => ev₁ v (φ v))
    (h₂ : IsEv B Ma M₁ ι ι' I e₂) : IsEv B M M₁ ι ι' I (e₂ ∘ₗ e₁) := by sorry
