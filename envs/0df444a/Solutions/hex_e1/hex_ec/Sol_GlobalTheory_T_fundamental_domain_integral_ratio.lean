-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_integral_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:10.706535+00:00
-- url     : https://prove2.me/submissions/49786c0b-834d-40a7-af6b-539fe803511c

import Mathlib
import Definitions.hex_5e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralRatio
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ac.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralRatioStatement
import Theorems.hex_43.hex_ca.Thm_GlobalTheory_setIntegral_fundamentalDomain_sublattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (M M' : Submodule ℤ (Fl g)), IsLat M → IsLat M' → M ≤ M' → ∀ (D : Set (Fl g)), IsAddFundamentalDomain M D volume → ∃ c : ℝ, c ≠ 0 ∧ ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (ψ : Fl g → V), Continuous ψ → (∀ l ∈ M', ∀ x, ψ (x + l) = ψ x) → ∀ D' : Set (Fl g), IsAddFundamentalDomain M' D' volume → ∫ x in D, ψ x = c • ∫ x in D', ψ x := by
  first | exact @GlobalTheory.setIntegral_fundamentalDomain_sublattice | exact GlobalTheory.setIntegral_fundamentalDomain_sublattice | (intros; apply GlobalTheory.setIntegral_fundamentalDomain_sublattice <;> assumption)
end _root_.GlobalTheory.T
