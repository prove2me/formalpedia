-- Prove2me | Theorems.hex_06.hex_43.Thm_GlobalTheory_TraceSemisimple_mem_spanAlg
-- name    : GlobalTheory.TraceSemisimple.mem_spanAlg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:21:21.342724+00:00
-- url     : https://prove2.me/theorems/064304a6-bd47-5cbd-92d2-4c364fa9b2d4
-- title:
--   Trace Semisimple: mem span Alg
-- statement:
--   The Trace Semisimple construction uses the mem span Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsSSRepOfTraceNondegenerate.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsSSRepOfTraceNondegenerate.lean#L20-L23

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_9e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open GlobalTheory GlobalTheory.TraceSemisimple

theorem GlobalTheory.TraceSemisimple.mem_spanAlg {Γ K : Type} [Group Γ] [Field K] {a : ℕ} (ρ : Γ →* GL (Fin a) K)
    (x : Matrix (Fin a) (Fin a) K) :
    x ∈ spanAlg ρ ↔ x ∈ Submodule.span K
      (Set.range fun g => ((ρ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K)) := by sorry
