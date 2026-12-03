-- Prove2me | Theorems.hex_05.hex_47.Thm_CoverDenseAlt_CoverDense_main
-- name    : CoverDenseAlt.CoverDense.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:22:00.32444+00:00
-- url     : https://prove2.me/theorems/05470858-6157-50b1-84ce-47875acc746b
-- title:
--   Cover Dense: main
-- statement:
--   The Cover Dense construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L208-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/ExistsPointsOverNumberFields.lean#L208-L238

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_ab.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtend
import Definitions.hex_ff.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_ExistsPointsOverNumberFields
import Theorems.hex_ff.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_Ht_JoinFacts_main
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open CoverDenseAlt CoverDenseAlt.CoverDense
open GlobalTheory.CompanionTheory.Ar.LocVal (homog_mul homog_coordProd aeval_scale)
open GlobalTheory.CompanionTheory.Ar.Ht.JoinFacts

theorem CoverDenseAlt.CoverDense.main {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type} [∀ k, Fintype (ι₁ k)]
    [∀ k, Fintype (ι₂ k)] {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] (i : Ω₂ →+* Ω₁) (y : (Σ k, ι₁ k) → Ω₁)
    (b : (Σ k, ι₂ k) → Ω₂) (c₁ : ∀ k, ι₁ k) (hc₁ : ∀ k, y ⟨k, c₁ k⟩ ≠ 0) (c₂ : ∀ k, ι₂ k)
    (hc₂ : ∀ k, b ⟨k, c₂ k⟩ ≠ 0) (hb : Birational b) {f : MRing ι₁} {a : K₁ → ℕ} (ha : IsMultiHomog f a)
    (hf : f ∉ mCoordIdeal y) :
    ∃ F : MRing ι₂, (∃ a, IsMultiHomog F a) ∧ F ∉ mCoordIdeal b ∧ ∀ (L : Type) [Field L] [NumberField L],
      ∀ w ∈ ptsOver L (mCoordIdeal b), aeval w F ≠ 0 →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (e : L →+* L') (v : (Σ k, ι₁ k) → L'),
          joinVec v (fun p => e (w p)) ∈ ptsOver L' (mCoordIdeal (joinVec y fun p => i (b p))) ∧ aeval v f ≠ 0 := by sorry
