-- Prove2me | Theorems.hex_1c.hex_db.Thm_GlobalTheory_WeilSeminorm_lintegral_thetaSum_le
-- name    : GlobalTheory.WeilSeminorm.lintegral_thetaSum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:32.14832+00:00
-- url     : https://prove2.me/theorems/1cdb4f82-36b9-5751-ac60-f13d24fe419a
-- title:
--   Weil Seminorm: lintegral theta Sum le
-- statement:
--   The Weil Seminorm construction uses the lintegral theta Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevBoundFiniteFamily.lean#L153-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SobolevBoundFiniteFamily.lean#L153-L186

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeil
import Definitions.hex_9e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralFundamentalDomainLeOfMeetsOrbits
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_ac.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameDomainStatement
import Definitions.hex_3e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeHermitianSignature
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundFiniteFamily
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory GlobalTheory.WeilSeminorm

theorem GlobalTheory.WeilSeminorm.lintegral_thetaSum_le (hKP : KP) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G₁ : Geo σ b a') (X : Chars F E) (om₁ : Rep σ G₁.V G₁.W)
    (om₁' : Rep σ G₁.V' G₁.W) (hT : IsTriple B G₁ X om₁ om₁') (m : ℕ) (φ : Fin m → (Fin b × Fin (b + a') → Af F) → ℂ)
    (hφ : ∀ j, φ j ∈ SB _) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ENNReal), C ≠ ⊤ ∧ ∀ f : Fin m → SInf F (Fin b × Fin (b + a')),
      ∫⁻ g₀ in G₁.M.dom, ‖thetaSum F (om₁ (g₀, 1) (∑ j, pureA F (f j) (φ j)))‖ₑ ∂G₁.M.μ ≤
        C * ∑ j, ENNReal.ofReal ((s.sup (schwartzSeminormFamily ℂ _ ℂ)) (f j)) := by sorry
