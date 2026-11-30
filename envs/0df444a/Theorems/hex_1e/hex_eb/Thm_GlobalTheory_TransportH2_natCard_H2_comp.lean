-- Prove2me | Theorems.hex_1e.hex_eb.Thm_GlobalTheory_TransportH2_natCard_H2_comp
-- name    : GlobalTheory.TransportH2.natCard_H2_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:18:58.276795+00:00
-- url     : https://prove2.me/theorems/1eebf5b7-0557-5fcf-9a2c-e26d7fb2a80e
-- title:
--   Transport H2: nat Card H2 comp
-- statement:
--   The Transport H2 construction uses the nat Card H2 comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCardH2CompEquiv.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NatCardH2CompEquiv.lean#L66-L69

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardH2CompEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
open GlobalTheory GlobalTheory.TransportH2
variable {R : Type} [CommRing R] {G Γ : Type} [Group G] [TopologicalSpace G] [Group Γ]
  [TopologicalSpace Γ] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul R M]

theorem GlobalTheory.TransportH2.natCard_H2_comp (i : G ≃ₜ* Γ) (rho : Representation R Γ M) :
    Nat.card (H2 (rho.comp i.toMulEquiv.toMonoidHom)) = Nat.card (H2 rho) := by sorry
