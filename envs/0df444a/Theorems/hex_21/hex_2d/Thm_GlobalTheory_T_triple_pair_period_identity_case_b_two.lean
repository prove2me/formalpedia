-- Prove2me | Theorems.hex_21.hex_2d.Thm_GlobalTheory_T_triple_pair_period_identity_case_b_two
-- name    : GlobalTheory.T.triple_pair_period_identity_case_b_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T12:18:20.428881+00:00
-- url     : https://prove2.me/theorems/212dacfb-021d-5ea0-acf0-8a55e5a1e3d8
-- title:
--   T: triple pair period identity case b two
-- statement:
--   The T construction uses the triple pair period identity case b two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseBTwo.lean#L130-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriplePairPeriodIdentityCaseBTwo.lean#L130-L370

import Mathlib
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_a4.hex_ed.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSchwartzBruhatPreserved
import Definitions.hex_40.hex_b6.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierInjectiveSchwartzBruhat
import Definitions.hex_66.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarIntegralUnitsScaling
import Definitions.hex_57.hex_fb.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaPartitionTriple
import Definitions.hex_2b.hex_d0.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaPartitionTripleAlt
import Definitions.hex_ec.hex_56.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsCompactSubgroupCharacter
import Definitions.hex_8c.hex_1e.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaLocalOpenSubgroup
import Definitions.hex_34.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzCharacterAverage
import Definitions.hex_6e.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSchwartzBruhatNonvanishingIntegral
import Definitions.hex_fd.hex_18.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalPartEvaluationConfigOne
import Definitions.hex_bb.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalPartEvaluationConfigTwo
import Definitions.hex_4b.hex_4d.Def_Development_AutomorphicArithmetic_DivisorFrames_SchwartzBruhatIntegralIdentity
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_3f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompactStatement
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_4d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyConstant
import Definitions.hex_cb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerThetaEval
import Definitions.hex_1f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartCaseB
import Definitions.hex_fe.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactStabilizerLineNormOneStatement
import Definitions.hex_d9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolumeStatement
import Definitions.hex_7f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactIdeleVolumeStatement
import Definitions.hex_08.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAbsPowerLocallyConstantStatement
import Definitions.hex_1a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriplePairPeriodIdentityCaseBTwo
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
open scoped Classical
open GlobalTheory.ConeBumpB GlobalTheory.LatVac
open GlobalTheory.Doubling (absE)
open scoped GlobalTheory.VacAny

theorem GlobalTheory.T.triple_pair_period_identity_case_b_two : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b))
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    CfgB B G G₁ H H' → IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ (ei : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
      (ev : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ),
    ei ≠ 0 → (∀ v, ev v (G.M'.vac v) = G₁.M'.vac v ∧ (SB _).map (ev v) = SB _) →
    (∀ f φ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) → e' (pure f φ) = pure (ei f) fun v => ev v (φ v)) →
    ∀ K : Subgroup (UA σ G.V'.J), IsStab B K →
    ∀ (v : Pl F) (μKv : Measure (KAt K (evFin F v))) (μv : Measure (idelesAt E (evFin F v))),
    IsNormK K (evFin F v) μKv → IsNormE E v μv →
    ∀ l : ((Fin b × Fin (a + b) → Fv F v) → ℂ) →ₗ[ℂ] ℂ,
    (∀ g ∈ UAt σ G₁.V' (evFin F v), ∀ ψ ∈ SB (Fin b × Fin (a + b) → Fv F v), ∀ ψ' ∈ SB (Fin b × Fin (a + b) → Fv F v),
      Acts (evFin F v) (om₁' (g, 1)) ψ ψ' → l ψ' = l ψ) →
    (∃ ψ ∈ SB (Fin b × Fin (a + b) → Fv F v), l ψ ≠ 0) →
    ∃ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v),
      coneFin B G.M' om' v (ev v) K μKv μv (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) φ ∈ SB (Fin b × Fin (a + b) → Fv F v) ∧
      l (coneFin B G.M' om' v (ev v) K μKv μv (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) φ) ≠ 0 := by sorry
