-- Prove2me | Theorems.hex_35.hex_45.Thm_GlobalTheory_ThetaCplV_setIntegral_deriv_eq_zero
-- name    : GlobalTheory.ThetaCplV.setIntegral_deriv_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:52.997716+00:00
-- url     : https://prove2.me/theorems/354528d9-b3cf-59cf-9f74-267701f55125
-- title:
--   Theta Cpl V: set Integral deriv eq zero
-- statement:
--   The Theta Cpl V construction uses the set Integral deriv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainMulRight.lean#L178-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFundamentalDomainMulRight.lean#L178-L222

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_ee.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitian
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaCplV
open scoped ComplexConjugate
open GlobalTheory.ThetaFacCompl
open MeasureTheory

theorem GlobalTheory.ThetaCplV.setIntegral_deriv_eq_zero {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (Γ : Subgroup G) [Countable Γ] (𝓕 : Set G)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (f f₁ : G → ℂ) (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (hf₁ : ∀ γ ∈ Γ, ∀ x, f₁ (γ * x) = f₁ x) (hc : Continuous f₁) (hi : IntegrableOn f 𝓕 μ)
    (hi₁ : IntegrableOn f₁ 𝓕 μ) (γ : Multiplicative ℝ →* G) (hγ : Continuous γ)
    (hd : ∀ x, HasDerivAt (fun t : ℝ => f (x * γ (Multiplicative.ofAdd t))) (f₁ x) 0) :
    ∫ x in 𝓕, f₁ x ∂μ = 0 := by sorry
