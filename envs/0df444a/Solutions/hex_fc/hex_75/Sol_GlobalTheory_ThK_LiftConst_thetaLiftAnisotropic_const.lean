-- Prove2me | solution 1 for GlobalTheory.ThK.LiftConst.thetaLiftAnisotropic_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T06:24:53.914122+00:00
-- url     : https://prove2.me/submissions/c34cac61-4bfc-4be9-a3e2-c6e2c2ecc39d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_e7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicInvariantSplitPlacesConstStatement
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariantStatement
import Definitions.hex_0b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteAdaptedPlaneThetaReductionStatement
import Definitions.hex_76.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteAdaptedPlaneThetaIdentity
import Definitions.hex_c2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaCuspidal
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_T_automorphic_invariant_split_places_const
import Theorems.hex_74.hex_cd.Thm_GlobalTheory_T_definite_adapted_plane_theta_identity
import Theorems.hex_73.hex_21.Thm_GlobalTheory_T_definite_adapted_plane_theta_reduction
import Theorems.hex_cc.hex_42.Thm_GlobalTheory_T_matched_theta_integral_rational_invariant
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple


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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LiftConst
namespace GlobalTheory.ThK.LiftConst
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → G.q = 0 → 1 ≤ G.p →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ c : ℂ,
      (∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' → ∀ fa fb fa' fb', Split2 W₁ H' X (G.M.I om Φ) fa fb →
        Split2 W₁ H' X (G.M'.I om' Φ') fa' fb' → fa = c • fa' ∧ fb = c • fb') →
      ∀ Φ, ∀ Φ' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ Φ' →
      IsCT H' (fun h => G.M.I om Φ h - c * G.M'.I om' Φ' h) 0 →
      (∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖G.M.I om Φ h - c * G.M'.I om' Φ' h‖ * (qht h : ℝ) ^ N ≤ C) →
      ∀ Φ₁, ∀ Φ₁' ∈ G.M'.So B.ψ B.τ₁, PolMatch B G X R Rf Φ₁ Φ₁' →
      ∀ (μ : Measure (UA σ G.W.J)) (𝓕 : Set (UA σ G.W.J)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ G.W.J) 𝓕 μ →
        ∀ g g' : UA σ G.V'.J, ∫ h in 𝓕, (G.M.I om Φ h - c * G.M'.I om' Φ' h) * (starRingEnd ℂ) (theta om' Φ₁' g h) ∂μ =
          ∫ h in 𝓕, (G.M.I om Φ h - c * G.M'.I om' Φ' h) * (starRingEnd ℂ) (theta om' Φ₁' g' h) ∂μ := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' R Rf hM hq hp d₁ W₁ H' i₀ i₁ hH' c hc Φ Φ' hΦ' hPM hCT hdec Φ₁ Φ₁' hΦ₁' hPM₁
    μ 𝓕 hμ h𝓕 g g'
  obtain ⟨T, hT⟩ := GlobalTheory.T.definite_adapted_plane_theta_identity hKP F E σ B a a' G X om om' R Rf hM hq hp d₁ W₁ H' i₀ i₁ hH' c hc Φ Φ' hΦ' hPM hCT hdec Φ₁ Φ₁'
    hΦ₁' hPM₁ μ 𝓕 hμ h𝓕
  exact GlobalTheory.T.automorphic_invariant_split_places_const hKP F E σ B a' G.V' G.q (a' - G.q) hM.triple.base hM.triple.geo.hV' T _
    (GlobalTheory.T.definite_adapted_plane_theta_reduction hKP F E σ B a a' G X om om' R Rf hM hq hp d₁ W₁ H' i₀ i₁ hH' c hc Φ Φ' hΦ' hPM hCT hdec Φ₁ Φ₁' hΦ₁' hPM₁
      μ 𝓕 hμ h𝓕)
    (GlobalTheory.T.matched_theta_integral_rational_invariant hKP F E σ B a a' G X om om' R Rf hM Φ₁' hΦ₁' μ 𝓕 _) hT g g'
end GlobalTheory.ThK.LiftConst
