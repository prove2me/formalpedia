-- Prove2me | solution 1 for GlobalTheory.T.rankinSelberg_kernel_zero_coeff_two_central_chars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:21:19.118115+00:00
-- url     : https://prove2.me/submissions/0bbaf220-603d-4ff9-89c1-bb757cb4fce2

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergKernelZeroCoeffTwoCentralChars
import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_05.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormRsHatLeConst
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralUpperMspan
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousIntegralOfCompact
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralRsHatZero
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_00.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergKernelZeroCoeffTwoCentralCharsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f1.hex_0a.Thm_GlobalTheory_RSResidue_rsHat_zero_props_two
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ω ω' : HChar E), ω.IsUnitary → ω'.IsUnitary → ∀ (φ φ' : Sm E a), φ.1 ∈ GlobalTheory.Petersson.bddForms E a ω → φ'.1 ∈ GlobalTheory.Petersson.bddForms E a ω' → ∀ (ℓ : Fin a) (Φ : (Fin a → Cinf E) → ℂ), GlobalTheory.CuspQuot.IsTest (GlobalTheory.RSTheta.rowSet E ℓ) Φ → ∀ (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin a → Af E), Continuous (fun g => GlobalTheory.RSThetaLow.rsHat ℓ φ.1 φ'.1 Φ J η g 0) ∧ (∃ C : ℝ, ∀ g, ‖GlobalTheory.RSThetaLow.rsHat ℓ φ.1 φ'.1 Φ J η g 0‖ ≤ C) ∧ (∀ (γ : GL (Fin a) E) (g : GA E a), GlobalTheory.RSThetaLow.rsHat ℓ φ.1 φ'.1 Φ J η (ratGL E a γ * g) 0 = GlobalTheory.RSThetaLow.rsHat ℓ φ.1 φ'.1 Φ J η g 0) ∧ ∀ (z : Neutral.B1.Ideles E) (g : GA E a), GlobalTheory.RSThetaLow.rsHat ℓ φ.1 φ'.1 Φ J η (GeneralLinearGroup.scalar (Fin a) z * g) 0 = ((ω.1 z : ℂˣ) : ℂ) * starRingEnd ℂ ((ω'.1 z : ℂˣ) : ℂ) * GlobalTheory.RSThetaLow.rsHat ℓ φ.1 φ'.1 Φ J η g 0 := by
  first | exact @GlobalTheory.RSResidue.rsHat_zero_props_two | exact GlobalTheory.RSResidue.rsHat_zero_props_two | (intros; apply GlobalTheory.RSResidue.rsHat_zero_props_two; all_goals assumption)
end _root_.GlobalTheory.T
