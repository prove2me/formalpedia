-- Prove2me | Theorems.hex_31.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_UnitBd_count
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitBd.count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:22.446005+00:00
-- url     : https://prove2.me/theorems/316a5fb4-c693-57eb-8508-55562b9a6486
-- title:
--   Unit Bd: count
-- statement:
--   The Unit Bd construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaIntegralRayFormula.lean#L17-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankOneThetaIntegralRayFormula.lean#L17-L61

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_2f.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionRayAsymptoticStatement
import Definitions.hex_7b.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayNormAndModuleFormulaStatement
import Definitions.hex_28.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaIntegralRayFormula
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitBd

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.UnitBd.count : PositivityTheory.Rg.Mass.Equi → ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ θ : ℝ →+* Ainf F, Continuous θ →
    ∀ (li : Measure (Ainf F)) (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)), IsStdInf li → (∀ v, IsStdV v (lam v)) →
    ∀ (ι : Type) [Fintype ι] (K : Set (ι → Ainf F)), IsCompact K → ∃ B : ℝ≥0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ENNReal.ofReal (ε ^ (Module.finrank ℚ F * Fintype.card ι)) * cnt θ ι K ε ≤ B := by sorry
