-- Prove2me | Theorems.hex_24.hex_94.Thm_GlobalTheory_MomOne_Translates_moments_of_translates
-- name    : GlobalTheory.MomOne.Translates.moments_of_translates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:03.261866+00:00
-- url     : https://prove2.me/theorems/2494d7d9-8a4e-5ea7-9f07-c17786b3983b
-- title:
--   Translates: moments of translates
-- statement:
--   The Translates construction uses the moments of translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmLatticeTranslationOperatorEqPhaseMulNegComp.lean#L288-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmLatticeTranslationOperatorEqPhaseMulNegComp.lean#L288-L368

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ae.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IteratedFDerivCombMem
import Definitions.hex_27.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeasureOfProducts
import Definitions.hex_5e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormSumProdLeOfCoord
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DifferentiableU1
import Definitions.hex_67.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLawsStatement
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeHeisenbergRelationsOneVariableStatement
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrimeStatement
import Definitions.hex_fb.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaVectorsSetupExistsEqSmulStatement
import Definitions.hex_05.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoordsStatement
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodularStatement
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOneStatement
import Definitions.hex_4e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPadicIntFrameChangeEtaleBasisStatement
import Definitions.hex_fc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslatesStatement
import Definitions.hex_8a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorsionLiftPairingInOrthogonalFrameStatement
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmLatticeTranslationOperatorEqPhaseMulNegComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Translates
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.Translates.moments_of_translates : ∀ (d q : ℕ) [Fact q.Prime] (lam : Qbar →+* ℂ_[q]) (δ : ℂ) (θ : ℂ → ℂ) (ι : ℂ ≃+* ℂ_[q]) (Ω : ℂ_[q]), d.Prime → d % 16 = 7 → Split d q → IsTh d θ → δ ≠ 0 → (∀ ι' : ℂ ≃+* ℂ_[q], ∃ Ω' : ℂ_[q], ‖Ω'‖ = 1 ∧ ThetaLaws ι' d (Ω' / ι' δ) θ) → (∀ z : Qbar, ι (z : ℂ) = lam z) → ‖Ω‖ = 1 → ThetaLaws ι d (Ω / ι δ) θ → ∀ (g : ℕ) (S : Setup g), S.d = d → S.Ok → ∀ (r : ℕ) (b : Fin r → Fin g → ℂ), S.NNBasis q b → ∀ e : (Fin g → ℂ) → ℂ, S.IsTheta e → S.AlgJets δ e → ∃ N : ℝ, ∀ t : Fin g → ℂ, S.PrimeTo q t → ∃ μ : C(Fin r → ℤ_[q], ℂ_[q]) →L[ℂ_[q]] ℂ_[q], ‖μ‖ = N ∧ MomentProperty lam Ω δ S b (fun _ : Fin 1 => t) μ (opU S.Hm t e) := by sorry
