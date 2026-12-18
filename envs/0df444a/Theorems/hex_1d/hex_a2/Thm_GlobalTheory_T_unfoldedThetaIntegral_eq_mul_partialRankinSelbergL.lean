-- Prove2me | Theorems.hex_1d.hex_a2.Thm_GlobalTheory_T_unfoldedThetaIntegral_eq_mul_partialRankinSelbergL
-- name    : GlobalTheory.T.unfoldedThetaIntegral_eq_mul_partialRankinSelbergL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:40:27.936489+00:00
-- url     : https://prove2.me/theorems/1da2b764-7549-5078-81e3-115deb3d0e4f
-- title:
--   T: unfolded Theta Integral eq mul partial Rankin Selberg L
-- statement:
--   The T construction uses the unfolded Theta Integral eq mul partial Rankin Selberg L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldedThetaIntegralEqMulPartialRankinSelbergLStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnfoldedThetaIntegralEqMulPartialRankinSelbergLStatement.lean#L9-L13

import Mathlib
import Definitions.hex_ac.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedThetaIntegralEqMulPartialRankinSelbergL
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_3a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldedThetaIntegralEqMulPartialRankinSelbergLStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.RSJ Filter Topology Formalism.UG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unfoldedThetaIntegral_eq_mul_partialRankinSelbergL : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (σ σ' : CG E a), 1 ≤ a → σ.IsUnitary → σ'.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), (∀ w ∈ T, ∀ w' : HeightOneSpectrum (𝓞 E), Ideal.comap (algebraMap ℤ (𝓞 E)) w'.asIdeal = Ideal.comap (algebraMap ℤ (𝓞 E)) w.asIdeal → w' ∈ T) → (∀ w ∉ T, ∀ x : w.adicCompletion E, (∀ y ∈ Ov E w, GlobalTheory.JSW.psiLoc w (x * y) = 1) ↔ x ∈ Ov E w) → UnrOutside T σ → UnrOutside T σ' → ∃ (N : ℕ) (Φ : (Fin a → Cinf E) → ℂ) (π π' : CuspSub E a) (φ φ' : GA E a → ℂ), CG.mk π = σ ∧ CG.mk π' = σ' ∧ φ ∈ GlobalTheory.JSW.mspanR π ∧ φ' ∈ GlobalTheory.JSW.mspanR π' ∧ φ ≠ 0 ∧ φ' ≠ 0 ∧ 0 < N ∧ ContDiff ℝ (⊤ : ℕ∞) Φ ∧ HasCompactSupport Φ ∧ (∀ ℓ : Fin a, (ℓ : ℕ) + 1 = a → tsupport Φ ⊆ {u | ∀ w, u ℓ w ≠ 0}) ∧ ∀ (μ : Measure (GA E a)) [μ.IsHaarMeasure] (𝓕 : Set (GA E a)), IsFundamentalDomain (ratGL E a).range 𝓕 μ → ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ x : ℝ, 0 < (H x).re ∧ (H x).im = 0) ∧ ∀ x : ℝ, 1 < x → GlobalTheory.RSJ.Zint μ 𝓕 φ φ' Φ N x = H x * ∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, locL (Ideal.absNorm w.1.asIdeal) (sat σ w.1) ((sat σ' w.1).map (Units.map (starRingEnd ℂ).toMonoidHom)) (x : ℂ) ∧ GlobalTheory.RSJ.Zint μ 𝓕 φ φ Φ N x = H x * ∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, locL (Ideal.absNorm w.1.asIdeal) (sat σ w.1) ((sat σ w.1).map (Units.map (starRingEnd ℂ).toMonoidHom)) (x : ℂ) ∧ GlobalTheory.RSJ.Zint μ 𝓕 φ' φ' Φ N x = H x * ∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, locL (Ideal.absNorm w.1.asIdeal) (sat σ' w.1) ((sat σ' w.1).map (Units.map (starRingEnd ℂ).toMonoidHom)) (x : ℂ) := by sorry
