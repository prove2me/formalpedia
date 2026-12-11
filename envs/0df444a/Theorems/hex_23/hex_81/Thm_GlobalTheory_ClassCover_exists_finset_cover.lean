-- Prove2me | Theorems.hex_23.hex_81.Thm_GlobalTheory_ClassCover_exists_finset_cover
-- name    : GlobalTheory.ClassCover.exists_finset_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:43:10.292674+00:00
-- url     : https://prove2.me/theorems/2381aab3-076a-5ec4-ab25-027810da1a42
-- title:
--   Class Cover: exists finset cover
-- statement:
--   The Class Cover construction uses the exists finset cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesFiniteClassDecomposition.lean#L65-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesFiniteClassDecomposition.lean#L65-L82

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowNormOneIdeleEqPrincipalMulIntegralUnit
import Definitions.hex_ca.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.ClassCover
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.ClassCover.exists_finset_cover : ∀ (L : Type) [Field L] [NumberField L],
    ∃ S : Finset (AfE ℚ L)ˣ, ∀ x : (AfE ℚ L)ˣ, ∃ s ∈ S, ∃ a : Lˣ, ∃ k ∈ intU ℚ L, x = s * ratId ℚ L a * k := by sorry
