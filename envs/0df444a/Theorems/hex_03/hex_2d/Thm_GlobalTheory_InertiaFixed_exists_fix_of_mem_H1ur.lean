-- Prove2me | Theorems.hex_03.hex_2d.Thm_GlobalTheory_InertiaFixed_exists_fix_of_mem_H1ur
-- name    : GlobalTheory.InertiaFixed.exists_fix_of_mem_H1ur
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:02:24.298645+00:00
-- url     : https://prove2.me/theorems/032d6391-bbb1-50c9-b4b2-1cc4ad81a97b
-- title:
--   Inertia Fixed: exists fix of mem H1ur
-- statement:
--   The Inertia Fixed construction uses the exists fix of mem H1ur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductFixedSubmoduleRestrictDual.lean#L82-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductFixedSubmoduleRestrictDual.lean#L82-L126

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_84.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedH1CardInvariantsStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_79.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardKerMulCardEq
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductFixedSubmoduleRestrictDual
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MemLoc_PdEx_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertiaFixed
open ReciprocityTheory.Gal
variable {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {D : Type} [Group D] [TopologicalSpace D]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (ρ : Representation R D M) (J : Subgroup D)
variable [hJ : J.Normal]

theorem GlobalTheory.InertiaFixed.exists_fix_of_mem_H1ur (h : ContAction ρ) (x : H1 ρ) (hx : x ∈ H1ur ρ J) :
    ∃ x' : H1 (fixRep ρ J), x' ∈ H1ur (fixRep ρ J) J ∧
      mapH1 (fixRep ρ J) ρ (fix ρ J).subtype continuous_of_discreteTopology (fun _ _ => rfl) x' = x := by sorry
