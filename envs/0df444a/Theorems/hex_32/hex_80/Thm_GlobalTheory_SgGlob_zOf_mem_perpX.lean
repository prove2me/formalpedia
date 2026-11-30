-- Prove2me | Theorems.hex_32.hex_80.Thm_GlobalTheory_SgGlob_zOf_mem_perpX
-- name    : GlobalTheory.SgGlob.zOf_mem_perpX
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:19:29.865982+00:00
-- url     : https://prove2.me/theorems/328010df-0eff-41a5-8caa-817c98a8a85c
-- title:
--   Sg Glob: z Of mem perp X
-- statement:
--   The Sg Glob construction uses the z Of mem perp X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/DiagMemCongruencePairs.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/DiagMemCongruencePairs.lean#L166-L167

import Mathlib
import Definitions.hex_e3.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrameLats
import Definitions.hex_72.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDifferentPair
import Definitions.hex_8f.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiagMemCongruencePairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SgGlob
variable {E : Type} [Field E] [NumberField E]
variable {σ : E →+* E} {n m r : ℕ} {J : Matrix (Fin n) (Fin n) E} {Jb : Matrix (Fin m) (Fin m) E}
omit [NumberField E]

theorem GlobalTheory.SgGlob.zOf_mem_perpX {T : E} {P : Matrix (Fin n) (Fin (r + 1)) E} (h : IsFrame σ J T P) :
    zOf P ∈ perpX σ J P := by sorry
