-- Prove2me | Theorems.hex_0c.hex_d1.Thm_GlobalTheory_Et_CovChar_Trip_pr13_fst
-- name    : GlobalTheory.Et.CovChar.Trip.pr13_fst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:41.074133+00:00
-- url     : https://prove2.me/theorems/0cd17914-f67c-5666-aa36-098b41ebf38c
-- title:
--   Trip: pr13 fst
-- statement:
--   The Trip construction uses the pr13 fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Pr13Snd.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Pr13Snd.lean#L19-L20

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_cd.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Pr13Snd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.CovChar GlobalTheory.Et.CovChar.Trip
variable {X Y : Scheme.{0}} (f : Y ⟶ X)

theorem GlobalTheory.Et.CovChar.Trip.pr13_fst : pr13 f ≫ pullback.fst f f = pullback.fst _ _ ≫ pullback.fst f f := by sorry
