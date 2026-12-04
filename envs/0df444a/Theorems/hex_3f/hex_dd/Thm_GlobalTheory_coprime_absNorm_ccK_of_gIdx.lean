-- Prove2me | Theorems.hex_3f.hex_dd.Thm_GlobalTheory_coprime_absNorm_ccK_of_gIdx
-- name    : GlobalTheory.coprime_absNorm_ccK_of_gIdx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:31:12.236185+00:00
-- url     : https://prove2.me/theorems/3fdd3677-b29e-5363-8046-855b4c324457
-- title:
--   Global Theory: coprime abs Norm cc K of g Idx
-- statement:
--   The Global Theory construction uses the coprime abs Norm cc K of g Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoprimeAbsNormCcKOfGIdx.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CoprimeAbsNormCcKOfGIdx.lean#L24-L35

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_9e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoprimeAbsNormCcKOfGIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open GlobalTheory

theorem GlobalTheory.coprime_absNorm_ccK_of_gIdx :
    ∀ (D : D7) (T p : ℕ), GIdx D.host T p → Nat.Coprime (Ideal.absNorm D.host.ccK) p := by sorry
