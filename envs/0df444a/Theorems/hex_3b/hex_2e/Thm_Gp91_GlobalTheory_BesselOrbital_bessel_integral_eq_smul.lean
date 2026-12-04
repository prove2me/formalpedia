-- Prove2me | Theorems.hex_3b.hex_2e.Thm_Gp91_GlobalTheory_BesselOrbital_bessel_integral_eq_smul
-- name    : Gp91.GlobalTheory.BesselOrbital.bessel_integral_eq_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:19.423345+00:00
-- url     : https://prove2.me/theorems/3b2e1c89-7de3-53e5-8e6c-b49ca849a21d
-- title:
--   Bessel Orbital: bessel integral eq smul
-- statement:
--   The Bessel Orbital construction uses the bessel integral eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselSettingGapDecay.lean#L24-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselSettingGapDecay.lean#L24-L54

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_74.hex_0e.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingGapBoundStatement
import Definitions.hex_6d.hex_2d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingGapBoundDualStatement
import Definitions.hex_87.hex_fe.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselFunctionLocalityInvariantFactorFiniteSumIm
import Definitions.hex_c9.hex_90.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_FactorizationOfConjHomogeneousAndHomogeneous
import Definitions.hex_a8.hex_87.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselPeriodAdjointPairStatement
import Definitions.hex_15.hex_6a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DecayThresholdsOfSpectralGapConditionImports
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_d0.hex_bf.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselSettingGapDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.BesselOrbital

theorem Gp91.GlobalTheory.BesselOrbital.bessel_integral_eq_smul : HypsG → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (l : R.H → Wp) (l' : R.H → Wq), R.IsDG ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → IsBeL R D.z D.π D.μW D.μN l → IsBeL R D.z' D.π' D.μW' D.μN l' → ∃ OO : Mx k r → (Wq →L[ℂ] Wp), ∀ F s, IsCoef R l l' F s → ∀ γ ∈ JF.Om k r D.z D.z', Integrable (JF.integrand D F γ) D.μSS ∧ B.JF D F γ = s • OO γ := by sorry
