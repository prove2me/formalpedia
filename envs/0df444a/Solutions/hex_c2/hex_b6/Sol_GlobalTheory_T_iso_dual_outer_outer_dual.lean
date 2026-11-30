-- Prove2me | solution 1 for GlobalTheory.T.iso_dual_outer_outer_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:37.399893+00:00
-- url     : https://prove2.me/submissions/bc45bb74-fe46-4fcb-9b8b-dbf9a450b47e

import Mathlib
import Definitions.hex_ca.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoOuterDual
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoOuterDualStatement
import Theorems.hex_aa.hex_f0.Thm_GlobalTheory_OneFunctional_Iso_dual
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_OneFunctional_Iso_outer
import Theorems.hex_c5.hex_14.Thm_GlobalTheory_OneFunctional_iso_outer_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι G : Type) [Fintype ι] [Group G] (V : ι → Type) [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)] [∀ τ, FiniteDimensional ℂ (V τ)] (ρ : ∀ τ, Representation ℂ G (V τ)), Iso (outer ρ).dual (outer fun τ => (ρ τ).dual) := by
  first | exact @GlobalTheory.OneFunctional.iso_outer_dual | exact GlobalTheory.OneFunctional.iso_outer_dual | (intros; apply GlobalTheory.OneFunctional.iso_outer_dual <;> assumption)
end _root_.GlobalTheory.T
