-- Prove2me | Theorems.hex_00.hex_92.Thm_GlobalTheory_ThK_coneInf_bump_ne_zero
-- name    : GlobalTheory.ThK.coneInf_bump_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:25:06.542579+00:00
-- url     : https://prove2.me/theorems/00929cca-220e-5ed2-a6bd-b2bc653af8bf
-- title:
--   Th K: cone Inf bump ne zero
-- statement:
--   The Th K construction uses the cone Inf bump ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferOfPlaneConfig.lean#L32-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleTransferOfPlaneConfig.lean#L32-L105

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedDoubleIntegralStatement
import Definitions.hex_60.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousKernelIntegralProdStatement
import Definitions.hex_60.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralUnfoldStatement
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralFoldStatement
import Definitions.hex_1b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralCompareStatement
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralEqualStatement
import Definitions.hex_88.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleTransferOfPlaneConfig
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ThK

theorem GlobalTheory.ThK.coneInf_bump_ne_zero : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a'))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    CfgA B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (b + 2 + a') → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (b + a') → Fv F v) → ℂ),
      ei ≠ 0 → (∀ v, ev v (G.M.vac v) = G₁.M.vac v ∧ (SB _).map (ev v) = SB _) →
      (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M.vac v) → e (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K → ∀ (μK : Measure (KAt K (evI F))) (μ : Measure (idelesAt E (evI F))),
      IsNormK K (evI F) μK → μ.IsHaarMeasure →
    ∀ l : SInf F (Fin b × Fin (b + a')) →L[ℂ] ℂ, l ≠ 0 →
      (∀ g ∈ UAt σ G₁.V (evI F), ∀ f f₁ : SInf F (Fin b × Fin (b + a')), Acts (evI F) (om₁ (g, 1)) f f₁ → l f₁ = l f) →
    ∀ T : SInf F (Fin (b + 2) × Fin (b + 2 + a')) →L[ℂ] SInf F (Fin b × Fin (b + a')), (∀ f, ⇑(T f) = coneInfFun B G.M om ei K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) f) →
      ∃ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')), l (T f) ≠ 0 := by sorry
