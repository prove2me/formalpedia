-- Prove2me | Theorems.hex_13.hex_d6.Thm_LateralTheory_E_SimplicialPieceDiscrete_disc0
-- name    : LateralTheory.E.SimplicialPieceDiscrete.disc0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:07.0372+00:00
-- url     : https://prove2.me/theorems/13d62145-42b0-5451-bb98-47648d2cce9c
-- title:
--   Simplicial Piece Discrete: disc0
-- statement:
--   The Simplicial Piece Discrete construction uses the disc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceDiscrete.lean#L52-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SimplicialPieceDiscrete.lean#L52-L70

import Definitions.hex_90.hex_47.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceRelations
import Definitions.hex_04.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_SimplicialPieceDiscrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.SimplicialPieceRelations SimplicialObject SimplicialObject.Augmented
open LateralTheory LateralTheory.E LateralTheory.E.SimplicialPieceDiscrete
variable (R : Type) [CommRing R]
variable {R}

theorem LateralTheory.E.SimplicialPieceDiscrete.disc0 : Disc0 := by sorry
