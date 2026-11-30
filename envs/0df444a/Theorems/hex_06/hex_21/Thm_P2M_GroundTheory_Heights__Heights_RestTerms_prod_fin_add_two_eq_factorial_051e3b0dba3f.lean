-- Prove2me | Theorems.hex_06.hex_21.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_prod_fin_add_two_eq_factorial_051e3b0dba3f
-- name    : P2M_GroundTheory_Heights__Heights_RestTerms_prod_fin_add_two_eq_factorial_051e3b0dba3f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:04:30.058585+00:00
-- url     : https://prove2.me/theorems/06216529-8ae0-5f01-bdae-6febce4a5b93
-- title:
--   P2 M Ground Theory Heights  Heights Rest Terms prod fin add two eq factorial 051e3b0dba3f: P2 M Ground Theory Heights  Heights Rest Terms prod fin add two eq factorial 051e3b0dba3f
-- statement:
--   The P2 M Ground Theory Heights  Heights Rest Terms prod fin add two eq factorial 051e3b0dba3f construction uses the P2 M Ground Theory Heights  Heights Rest Terms prod fin add two eq factorial 051e3b0dba3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PTotalIdentity.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/RemainderTerms/PTotalIdentity.lean#L21-L30

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_bd.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsComb
import Definitions.hex_5e.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PTotalIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open Finset

theorem P2M_GroundTheory_Heights__Heights_RestTerms_prod_fin_add_two_eq_factorial_051e3b0dba3f (n : ℕ) :
    ∏ j : Fin n, ((j : ℚ) + 2) = ((n + 1).factorial : ℚ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RestTerms».«prod_fin_add_two_eq_factorial» := P2M_GroundTheory_Heights__Heights_RestTerms_prod_fin_add_two_eq_factorial_051e3b0dba3f
