-- Prove2me | Theorems.hex_1d.hex_8f.Thm_LateralTheory_EtaleFoundations_acyc_stair_of
-- name    : LateralTheory.EtaleFoundations.acyc.stair_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:55:31.228803+00:00
-- url     : https://prove2.me/theorems/1d8f7545-9a34-5278-a293-6b9c3089dc10
-- title:
--   acyc: stair of
-- statement:
--   The acyc construction uses the stair of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorVanishing.lean#L103-L113

import Definitions.hex_fd.hex_a2.Def_Development_EtaleCohomology_TateTwists_TensorVanishing_TensZero
import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory.EtaleFoundations.acyc LateralTheory.EtaleFoundations.stairPf

theorem LateralTheory.EtaleFoundations.acyc.stair_of (hS : Step) : LateralTheory.EtaleFoundations.acyc.stair := by sorry
