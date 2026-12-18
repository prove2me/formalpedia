-- Prove2me | solution 1 for GlobalTheory.T.rankinSelberg_sameDegree_meromorphic_continuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T04:37:01.184088+00:00
-- url     : https://prove2.me/submissions/03a5d52a-d4ed-47b4-9e4a-8ef4ee21771f

import Mathlib
import Definitions.hex_06.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergSameDegreeMeromorphicContinuation
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_98.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergSameDegreeMeromorphicContinuationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_43.hex_d2.Thm_GlobalTheory_RSNonvan_samedeg_continuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (σ σ' : CG E a), 1 ≤ a → σ.IsUnitary → σ'.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), IsGood T → UnrOutside T σ → UnrOutside T σ' → ∃ F : ℂ → ℂ, (∀ x : ℝ, 0 < x → AnalyticAt ℂ F (x : ℂ)) ∧ (σ ≠ σ' → F 1 = 0) ∧ ∀ x : ℝ, 1 < x → HasProd (fun w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} => lfac σ σ' (x : ℂ) w.1) (F x / ((x : ℂ) - 1)) := by
  first
  | exact @GlobalTheory.RSNonvan.samedeg_continuation
  | exact GlobalTheory.RSNonvan.samedeg_continuation
  | (intros; apply GlobalTheory.RSNonvan.samedeg_continuation <;> assumption)
end _root_.GlobalTheory.T
