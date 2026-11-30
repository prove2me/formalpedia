-- Prove2me | Theorems.hex_36.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_exists_mul_le_one
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_mul_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:53.855497+00:00
-- url     : https://prove2.me/theorems/365faabe-26d2-57c2-a434-6c4329b88659
-- title:
--   Loc Frame: exists mul le one
-- statement:
--   The Loc Frame construction uses the exists mul le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L33-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GluedLatticeLocalization.lean#L33-L63

import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_28.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.exists_mul_le_one {v w : FinitePlace L} (hvw : w ≠ v) (a : L) :
    ∃ t : 𝓞 L, t ∉ v.maximalIdeal.asIdeal ∧ w ((t : L) * a) ≤ 1 := by sorry
