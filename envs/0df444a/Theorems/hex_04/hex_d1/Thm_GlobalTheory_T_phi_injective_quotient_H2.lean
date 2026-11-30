-- Prove2me | Theorems.hex_04.hex_d1.Thm_GlobalTheory_T_phi_injective_quotient_H2
-- name    : GlobalTheory.T.phi_injective_quotient_H2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:16:21.833066+00:00
-- url     : https://prove2.me/theorems/04d1d648-a342-4fe6-b47b-c75d22b0f52f
-- title:
--   T: phi injective quotient H2
-- statement:
--   The T construction uses the phi injective quotient H2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiInjectiveQuotientH2Statement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiInjectiveQuotientH2Statement.lean#L7-L8

import Mathlib
import Definitions.hex_a5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiInjectiveQuotientH2
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_36.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiInjectiveQuotientH2Statement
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

theorem GlobalTheory.T.phi_injective_quotient_H2 : ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G], PadicCoeff p O → ∀ {ε : G →* Oˣ}, Continuous (fun g : G => ((ε g : Oˣ) : O)) → ∀ z : H2 (twist ε O), Function.Bijective (fun a : O => a • z) → ∀ k : ℕ, Function.Injective (phi ε z (O ⧸ IsLocalRing.maximalIdeal O ^ k)) := by sorry
