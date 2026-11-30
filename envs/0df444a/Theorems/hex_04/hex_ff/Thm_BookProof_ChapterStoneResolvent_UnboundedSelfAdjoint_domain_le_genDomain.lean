-- Prove2me | Theorems.hex_04.hex_ff.Thm_BookProof_ChapterStoneResolvent_UnboundedSelfAdjoint_domain_le_genDomain
-- name    : BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.domain_le_genDomain
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T20:28:22.102785+00:00
-- url     : https://prove2.me/theorems/04ff8233-3c0e-4b06-b6ce-9dd074222d29
-- title:
--   The Lean 4 theorem `domain_le_genDomain` in the `ChapterStoneTheorem` chapter of the timepiece formalization
-- statement:
--   Formal statement of `BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.domain_le_genDomain` from the timepiece Lean 4 formalization: the domain of a self-adjoint operator is contained in the domain of the generator of its unitary group.
-- source:
--   https://github.com/leonardopedro/timepiece

-- Generated from ChapterStoneTheorem.lean — theorem BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.domain_le_genDomain
import Mathlib
import Definitions.hex_da.hex_bf.Def_ChapterStoneTheorem
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup
open BookProof.ChapterStoneResolvent


open scoped InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem BookProof.ChapterStoneResolvent.UnboundedSelfAdjoint.domain_le_genDomain (T : UnboundedSelfAdjoint H) :
    T.domain ≤ T.stoneGroup.genDomain := by sorry
