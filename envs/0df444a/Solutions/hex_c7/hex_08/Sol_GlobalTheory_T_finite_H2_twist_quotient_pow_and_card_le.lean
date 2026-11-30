-- Prove2me | solution 1 for GlobalTheory.T.finite_H2_twist_quotient_pow_and_card_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:01:16.08055+00:00
-- url     : https://prove2.me/submissions/63707f4e-fc92-4b96-a3cb-fab87690e5e0

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2QuotientFiniteCard
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_2f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2QuotientFiniteCardStatement
import Theorems.hex_1c.hex_2c.Thm_GlobalTheory_QuotientH2Count_h2_quot_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] {G : Type} [Group G] [TopologicalSpace G], Formalism.GaloisCohomology.LocalTateDualityK → FiniteDimensional ℚ_[p] K → PadicCoeff p O → ∀ (i : G ≃ₜ* GK p K) {ε : G →* Oˣ}, IsCyc p K (carry i ε) → ∀ k : ℕ, Finite (H2 (twist ε (O ⧸ IsLocalRing.maximalIdeal O ^ k))) ∧ Nat.card (H2 (twist ε (O ⧸ IsLocalRing.maximalIdeal O ^ k))) ≤ Nat.card (O ⧸ IsLocalRing.maximalIdeal O ^ k) := by
  first | exact @GlobalTheory.QuotientH2Count.h2_quot_card | exact GlobalTheory.QuotientH2Count.h2_quot_card | (intros; apply GlobalTheory.QuotientH2Count.h2_quot_card <;> assumption)
end _root_.GlobalTheory.T
