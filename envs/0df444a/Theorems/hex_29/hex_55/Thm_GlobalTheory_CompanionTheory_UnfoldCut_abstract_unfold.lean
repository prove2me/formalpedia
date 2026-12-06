-- Prove2me | Theorems.hex_29.hex_55.Thm_GlobalTheory_CompanionTheory_UnfoldCut_abstract_unfold
-- name    : GlobalTheory.CompanionTheory.UnfoldCut.abstract_unfold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:26.169541+00:00
-- url     : https://prove2.me/theorems/295550aa-379f-5897-822a-c358e4322ece
-- title:
--   Unfold Cut: abstract unfold
-- statement:
--   The Unfold Cut construction uses the abstract unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceAdelicGLCmField.lean#L146-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/T2SpaceAdelicGLCmField.lean#L146-L276

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_35.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAdelicFourierSeparatingCharsVanish
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_2a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyStableSubspaces
import Definitions.hex_fa.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceAdelicGLCmField
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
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
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldCut
variable {D G : Type} [Group D] [Countable D] [Group G] [MeasurableSpace G] [MeasurableMul G]

theorem GlobalTheory.CompanionTheory.UnfoldCut.abstract_unfold
    (ι : D →* G) (hι : Function.Injective ι) (θD : Monoid.End D) (θ : Monoid.End G)
    (hθ : ∀ d, θ (ι d) = ι (θD d)) (μ : Measure G) [μ.IsMulLeftInvariant]
    {F : Set G} (hF : IsFundamentalDomain ι.range F μ)
    {S C : Set G} (hS : MeasurableSet S) (hSinv : ∀ g x, ι g * x ∈ S ↔ x ∈ S)
    (hC : μ C ≠ ∞) (hSC : S ⊆ (ι.range : Set G) * C)
    (φ : G → ℂ) (M : ℝ) (hM : ∀ g, ‖φ g‖ ≤ M)
    (hφm : ∀ d : D, Measurable fun x => φ (twConj θ x (ι d)))
    (hfin : {d : D | ∃ x ∈ C, φ (twConj θ x (ι d)) ≠ 0}.Finite)
    (Tm : D → ℂ)
    (hT0 : ∀ δ, (∀ x, hh S θ ι φ x δ = 0) → Tm δ = 0)
    (habs : ∀ δ : D,
      ∫⁻ x in F, ∑' q : ι.range ⧸ ((twCent θD δ).map ι).subgroupOf ι.range,
        ‖hh S θ ι φ (((q.out : ι.range) : G)⁻¹ * x) δ‖ₑ ∂μ ≠ ∞ →
      Tm δ = ∫ x in F, ∑' q : ι.range ⧸ ((twCent θD δ).map ι).subgroupOf ι.range,
        hh S θ ι φ (((q.out : ι.range) : G)⁻¹ * x) δ ∂μ) :
    (Function.support fun c : Quot (TwConjugate θD) => Tm (Quot.out c)).Finite ∧
      ∫ x in F, S.indicator (1 : G → ℂ) x * ∑ᶠ d, φ (twConj θ x (ι d)) ∂μ =
        ∑ᶠ c : Quot (TwConjugate θD), Tm (Quot.out c) := by sorry
