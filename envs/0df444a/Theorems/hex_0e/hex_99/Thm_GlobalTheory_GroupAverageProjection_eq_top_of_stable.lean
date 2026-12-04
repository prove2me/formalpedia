-- Prove2me | Theorems.hex_0e.hex_99.Thm_GlobalTheory_GroupAverageProjection_eq_top_of_stable
-- name    : GlobalTheory.GroupAverageProjection.eq_top_of_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:42:54.150583+00:00
-- url     : https://prove2.me/theorems/0e997fed-c116-5732-a2dc-6bb76b2368fc
-- title:
--   Group Average Projection: eq top of stable
-- statement:
--   The Group Average Projection construction uses the eq top of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L200-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L200-L221

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GroupAverageProjection
open GlobalTheory.PRep
variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.GroupAverageProjection.eq_top_of_stable (ρ : Representation ℂ G W) (hρ : ρ.IsIrreducible) {U : Submodule ℂ W} (e : W →ₗ[ℂ] U)
    (he : ∀ u : U, e u = u) (E : Submodule ℂ U) (hE : E ≠ ⊥) (hs : ∀ g, ∀ u ∈ E, e (ρ g u) ∈ E) : E = ⊤ := by sorry
