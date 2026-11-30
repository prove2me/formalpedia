-- Prove2me | Theorems.hex_31.hex_a9.Thm_GlobalTheory_ConjugationEquiv_coe_conjEquiv_symm
-- name    : GlobalTheory.ConjugationEquiv.coe_conjEquiv_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:52:58.112422+00:00
-- url     : https://prove2.me/theorems/31a934a0-f1b1-4d43-a688-e62b07fdbd86
-- title:
--   Conjugation Equiv: coe conj Equiv symm
-- statement:
--   The Conjugation Equiv construction uses the coe conj Equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CoeConjEquivSymm.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CoeConjEquivSymm.lean#L29-L31

import Mathlib
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CoeConjEquivSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugationEquiv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ConjugationEquiv.coe_conjEquiv_symm (N : Subgroup G) (b : G)
    (hb : ∀ u : G, u ∈ N ↔ b * u * b⁻¹ ∈ N) (u : N) :
    (((conjEquiv N b hb).symm u : N) : G) = b⁻¹ * (u : G) * b := by sorry

attribute [defeq] GlobalTheory.ConjugationEquiv.coe_conjEquiv_symm
