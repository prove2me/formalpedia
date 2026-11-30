-- Prove2me | Theorems.hex_0c.hex_f2.Thm_GlobalTheory_GeomBijIso_charZero_residueField
-- name    : GlobalTheory.GeomBijIso.charZero_residueField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:49.565918+00:00
-- url     : https://prove2.me/theorems/0cf28909-e3c8-522f-a9d3-b41e1e812270
-- title:
--   Geom Bij Iso: char Zero residue Field
-- statement:
--   The Geom Bij Iso construction uses the char Zero residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenIsoOfBijectiveGeom.lean#L8-L12

import Mathlib
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegrallyClosedInFractionFieldPowerSeries
import Definitions.hex_d7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.GeomBijIso

theorem GlobalTheory.GeomBijIso.charZero_residueField {K : Type} [Field K] [CharZero K] {T : Scheme.{0}}
    (q : T ⟶ Spec (.of K)) (t : T) : CharZero (T.residueField t) := by sorry
