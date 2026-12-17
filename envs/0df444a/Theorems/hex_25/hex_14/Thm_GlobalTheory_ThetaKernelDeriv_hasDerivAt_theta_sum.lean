-- Prove2me | Theorems.hex_25.hex_14.Thm_GlobalTheory_ThetaKernelDeriv_hasDerivAt_theta_sum
-- name    : GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:26:41.857716+00:00
-- url     : https://prove2.me/theorems/25148746-20d5-51e4-a8a0-152ab845aa0a
-- title:
--   Theta Kernel Deriv: has Deriv At theta sum
-- statement:
--   The Theta Kernel Deriv construction uses the has Deriv At theta sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairThetaUniformBoundFamily.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairThetaUniformBoundFamily.lean#L55-L69

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_1f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamily
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
noncomputable section

theorem GlobalTheory.ThetaKernelDeriv.hasDerivAt_theta_sum : KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (Y : Spc F E n) (W : Spc F E d) (M : Model σ Y W) (χY χW : Chr F E) (om : Rep σ Y W) (r s r' s' : ℕ), IsPair B M χY χW om r s r' s' → ∀ (m : ℕ) (φ : Fin m → (Fin n × Fin d → Af F) → ℂ) (f : ℝ → Fin m → SInf F (Fin n × Fin d)) (f₁ : Fin m → SInf F (Fin n × Fin d)), (∀ i, φ i ∈ SB (Fin n × Fin d → Af F)) → (∀ i, Tendsto (fun t : ℝ => t⁻¹ • (f t i - f 0 i)) (𝓝[≠] 0) (𝓝 (f₁ i))) → ∀ g h, HasDerivAt (fun t : ℝ => theta om (∑ i, pureA F (f t i) (φ i)) g h) (theta om (∑ i, pureA F (f₁ i) (φ i)) g h) 0 := by sorry
