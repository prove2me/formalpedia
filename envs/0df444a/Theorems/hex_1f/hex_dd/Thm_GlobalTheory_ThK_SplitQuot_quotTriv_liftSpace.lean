-- Prove2me | Theorems.hex_1f.hex_dd.Thm_GlobalTheory_ThK_SplitQuot_quotTriv_liftSpace
-- name    : GlobalTheory.ThK.SplitQuot.quotTriv_liftSpace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:58:25.412874+00:00
-- url     : https://prove2.me/theorems/1fdd90b2-2228-5fa4-afc6-063a273ea026
-- title:
--   Split Quot: quot Triv lift Space
-- statement:
--   The Split Quot construction uses the quot Triv lift Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTowerAdaptedPlanesThird.lean#L606-L672
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTowerAdaptedPlanesThird.lean#L606-L672

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_fa.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnity
import Definitions.hex_2f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedLocalRealPlaceScalingStatement
import Definitions.hex_70.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeHyperbolicPlaneResidueStatement
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_c7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalSphericalValue
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Definitions.hex_e1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryAction
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarModelUnitaryActionStatement
import Definitions.hex_25.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearWittModelLocalStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_48.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocalStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExistsStatement
import Definitions.hex_34.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConductStatement
import Definitions.hex_e2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticHermitianSkewStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomainStatement
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSpanLocalTensorsStatement
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalDarbouxFixesThetaDistributionStatement
import Definitions.hex_2c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedIrreducibleAdmissibleStatement
import Definitions.hex_e6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothUnitaryHomSpaceDimensionStatement
import Definitions.hex_d8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroInvariantTrilinearForm
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSubmoduleInImageSpanStatement
import Definitions.hex_65.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneGramOfComplementStatement
import Definitions.hex_32.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionFactorizesAlmostAllStatement
import Definitions.hex_26.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorSchwartzBruhatStatement
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTowerAdaptedPlanesThird
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.LiftConst
open GlobalTheory.ThK.SplitInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitQuot
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem GlobalTheory.ThK.SplitQuot.quotTriv_liftSpace : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → 1 ≤ G.q →
    ∀ (d₁ : ℕ) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ) (sp : ∀ j : ℕ, Spc F E (d₁ - 2 * j))
      (pl : ∀ j : ℕ, Plane E (d₁ - 2 * j) (d₁ - 2 * (j + 1))), H'.IsAdapted σ B G.W (sp 0) i₀ i₁ →
      (∀ i < G.p, IsIsoPlane σ B (pl i) (sp i) (sp (i + 1))) → ∀ c : ℂ,
      BetaZero (sp 0) H' X.α X.β ((a' : ℝ) / 2) ((a : ℝ) / 2) (Diffs B G X om om' R Rf c) →
      (∀ j < G.p, BetaZero (sp (j + 1)) (pl j) X.α X.β ((a' : ℝ) / 2) (zb a j) (Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) j)) →
      ∀ i < G.p, ∀ f ∈ Lev B X a a' H' sp pl (Diffs B G X om om' R Rf c) i, IsCT (W := sp i) (pl i) f 0 → (∀ N : ℕ, ∃ C : ℝ, ∀ h, ‖f h‖ * (qht h : ℝ) ^ N ≤ C) →
      ∀ co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F G.V'.J) (incM F (sp i).J)) (Fin a' × Fin (d₁ - 2 * i)),
        (∀ x : Matrix (Fin a') (Fin (d₁ - 2 * i)) E, ∃ y z : Fin a' × Fin (d₁ - 2 * i) → F,
          co.e (incM F x) = (fun k => algebraMap F (AF F) (y k), fun k => algebraMap F (AF F) (z k))) →
      ∀ om₁ : UA σ G.V'.J × UA σ (sp i).J →* Module.End ℂ ((Fin a' × Fin (d₁ - 2 * i) → AF F) → ℂ),
        IsUWeilPair (cA σ) (adeleClass F) B.ψ (-1) (incM F G.V'.J) (incM F (sp i).J) co X.α (X.α / X.β) om₁ →
      ∀ Φ ∈ schA F (Fin a' × Fin (d₁ - 2 * i)), ∀ (μ : Measure (UA σ (sp i).J)) (𝓕 : Set (UA σ (sp i).J)), μ.IsHaarMeasure →
        IsFundamentalDomain (ratU σ (sp i).J) 𝓕 μ →
      ∃ T : Finset (Pl F), ∀ v : Pl F, v ∉ T → SplitsFully E v → QuotTriv (UAtSub σ G.V' (evFin F v)) (liftSpace (X := G.V') (W := sp i) om₁ Φ μ 𝓕 f v) := by sorry
