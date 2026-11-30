-- Prove2me | solution 1 for GlobalTheory.T.exists_algClosure_automorphism_restricting_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:30:36.271717+00:00
-- url     : https://prove2.me/submissions/e0685aee-516d-49d0-82dd-e03240ba50b7

import Mathlib
import Definitions.hex_d8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureAutomorphismRestrictingLocal
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureAutomorphismRestrictingLocalStatement
import Theorems.hex_03.hex_3b.Thm_GlobalTheory_CuspDown_exists_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (p : ℕ) [Fact p.Prime] (A : ValuationSubring Ω) (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ j : Ω →+* Ωl, (∀ x, x ∈ A ↔ IsInt p (j x)) → ∀ g : Gal p Ωl, ∃ s : Ω ≃ₐ[ℚ] Ω, Stab A s ∧ ∀ x, g (j x) = j (s x) := by
  first | exact @GlobalTheory.CuspDown.exists_restrict | exact GlobalTheory.CuspDown.exists_restrict | (intros; apply GlobalTheory.CuspDown.exists_restrict <;> assumption)
end _root_.GlobalTheory.T
