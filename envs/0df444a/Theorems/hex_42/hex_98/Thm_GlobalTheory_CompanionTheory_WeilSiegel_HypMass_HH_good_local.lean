-- Prove2me | Theorems.hex_42.hex_98.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_HH_good_local
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH.good_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:22:18.842363+00:00
-- url     : https://prove2.me/theorems/42989eb4-0328-5cc6-8b53-3ffadbc3229a
-- title:
--   HH: good local
-- statement:
--   The HH construction uses the good local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/InvOneSubBounds.lean#L88-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeil/ArchimedeanSiegelWeil/PlaceIntegrals/InvOneSubBounds.lean#L88-L258

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_d7.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientInductionLeftStatement
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeriesStatement
import Definitions.hex_f4.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorsContentDecompositionStatement
import Definitions.hex_3a.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIsotropicOrbitOfE0Statement
import Definitions.hex_26.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingLatticeMeasureStatement
import Definitions.hex_2f.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolumeStatement
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSiegelWeilUnramifiedMeasureStatement
import Definitions.hex_12.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficientStatement
import Definitions.hex_16.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_InvOneSubBounds
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH.good_local (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (n : ℕ) (hn1 : 1 ≤ n)
    (hnM : 2 * n < M)
    (h₀ : ∀ a b : Fin n, σ ((0 : Matrix (Fin n) (Fin n) E) b a) = (0 : Matrix (Fin n) (Fin n) E) a b)
    (h₁ : ∀ a b : Fin (n + 1), σ ((0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) b a) = (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) a b)
    (h₂ : ∀ a b : Fin 1, σ ((0 : Matrix (Fin 1) (Fin 1) E) b a) = (0 : Matrix (Fin 1) (Fin 1) E) a b)
    (d : ℕ) (b : Module.Basis (Fin d) F E) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ lam : Measure (Fv F v), IsStdV v lam →
      ∀ (m : HermR (Fv F v) σ (n + 1) → Measure (Fin (n + 1) → Fin (M + 2) → Fv F v ⊗[F] E))
        (m₁ : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin (M + 2) → Fv F v ⊗[F] E))
        (m' : HermR (Fv F v) σ n → Measure (Fin n → Fin M → Fv F v ⊗[F] E)),
      IsGramFibFree (Fv F v) σ (hypOne J) (n + 1) (coordW (Fv F v) b lam (n + 1) (M + 2)) (coordHerm (Fv F v) σ b lam (n + 1)) m →
      IsGramFibFree (Fv F v) σ (hypOne J) 1 (coordW (Fv F v) b lam 1 (M + 2)) (coordHerm (Fv F v) σ b lam 1) m₁ →
      IsGramFibFree (Fv F v) σ J n (coordW (Fv F v) b lam n M) (coordHerm (Fv F v) σ b lam n) m' →
      m (hermOf (Fv F v) σ (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) E) h₁) (latV b v) =
          m' (hermOf (Fv F v) σ (0 : Matrix (Fin n) (Fin n) E) h₀) (latV b v) *
            m₁ (hermOf (Fv F v) σ (0 : Matrix (Fin 1) (Fin 1) E) h₂) (primV σ J b v) *
            ENNReal.ofReal (zetaV E v (M + 1 - n)) ∧
        m₁ (hermOf (Fv F v) σ (0 : Matrix (Fin 1) (Fin 1) E) h₂) (latV b v) =
          m₁ (hermOf (Fv F v) σ (0 : Matrix (Fin 1) (Fin 1) E) h₂) (primV σ J b v) *
            ENNReal.ofReal (zetaV E v (M + 1)) := by sorry
