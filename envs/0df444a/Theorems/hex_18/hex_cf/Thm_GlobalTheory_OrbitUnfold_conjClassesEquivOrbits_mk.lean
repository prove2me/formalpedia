-- Prove2me | Theorems.hex_18.hex_cf.Thm_GlobalTheory_OrbitUnfold_conjClassesEquivOrbits_mk
-- name    : GlobalTheory.OrbitUnfold.conjClassesEquivOrbits_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:15:57.832959+00:00
-- url     : https://prove2.me/theorems/18cf5245-fc2b-4e9f-95b3-26b274685d58
-- title:
--   Orbit Unfold: conj Classes Equiv Orbits mk
-- statement:
--   The Orbit Unfold construction uses the conj Classes Equiv Orbits mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumConjClassesCentralizerOrbitsEqPairOrbits.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumConjClassesCentralizerOrbitsEqPairOrbits.lean#L24-L26

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Definitions.hex_88.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitRelFibredEquivariantStatement
import Definitions.hex_fe.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMassStatement
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSupportStabilizerWeightedPairTermStatement
import Definitions.hex_1b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumConjClassesCentralizerOrbitsEqPairOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.OrbitUnfold GlobalTheory.OrbitUnfold.ConjSelf
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold

theorem GlobalTheory.OrbitUnfold.conjClassesEquivOrbits_mk {Γ : Type} [Group Γ] (γ : Γ) :
    conjClassesEquivOrbits Γ (Quotient.mk (IsConj.setoid Γ) γ) =
      Quotient.mk (MulAction.orbitRel Γ (ConjSelf Γ)) (of γ) := by sorry
