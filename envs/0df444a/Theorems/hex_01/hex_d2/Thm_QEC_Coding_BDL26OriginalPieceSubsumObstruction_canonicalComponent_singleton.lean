-- Prove2me | Theorems.hex_01.hex_d2.Thm_QEC_Coding_BDL26OriginalPieceSubsumObstruction_canonicalComponent_singleton
-- name    : QEC.Coding.BDL26OriginalPieceSubsumObstruction.canonicalComponent_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T13:04:52.272298+00:00
-- url     : https://prove2.me/theorems/01d2339b-6e12-466b-a61d-fe33624632ba
-- title:
--   BDL26 Original Piece Subsum Obstruction: canonical Component singleton
-- statement:
--   The BDL26 Original Piece Subsum Obstruction construction uses the canonical Component singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/OriginalPieceSubsumObstruction.lean#L207-L223
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/OriginalPieceSubsumObstruction.lean#L207-L223

import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_6e.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformComponentMask
import Definitions.hex_cd.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_Consistency
import Definitions.hex_75.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_OriginalPieceSubsumObstruction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26OriginalPieceSubsumObstruction
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks BDL26UniformHistoryObstruction MultiscaleDecoder
open scoped Classical BigOperators

theorem QEC.Coding.BDL26OriginalPieceSubsumObstruction.canonicalComponent_singleton (S : OddScale) (j : Nat)
    (p : FamilyZ S (2*j+4) (TopIndex (2*j+4)))
    (hp : (upperSyndrome S j).val p ≠ 0) :
    canonicalComponent S j p hp =
      {BDL26UniformTopOwnerIsolation.topNode S (2*j+3) (topOwner S j p)} := by sorry
