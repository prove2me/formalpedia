-- Prove2me | Theorems.hex_28.hex_bc.Thm_GlobalTheory_UniModVec_mem_uniM_iff_nat
-- name    : GlobalTheory.UniModVec.mem_uniM_iff_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:36:34.236318+00:00
-- url     : https://prove2.me/theorems/28bc75c0-d90d-52c0-8b27-7c90a5949eec
-- title:
--   Uni Mod Vec: mem uni M iff nat
-- statement:
--   The Uni Mod Vec construction uses the mem uni M iff nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ConsMemUniMIffMapSubSmul.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ConsMemUniMIffMapSubSmul.lean#L7-L19

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_12.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ConsMemUniMIffMapSubSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.UniModVec

theorem GlobalTheory.UniModVec.mem_uniM_iff_nat (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (l : List M) :
    l ∈ uniM R M ↔ ∃ f : ℕ → M →ₗ[R] R, ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      f i l[j] = if i = j then 1 else 0 := by sorry
