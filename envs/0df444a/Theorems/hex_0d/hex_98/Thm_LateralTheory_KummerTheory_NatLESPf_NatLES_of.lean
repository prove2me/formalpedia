-- Prove2me | Theorems.hex_0d.hex_98.Thm_LateralTheory_KummerTheory_NatLESPf_NatLES_of
-- name    : LateralTheory.KummerTheory.NatLESPf.NatLES_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:30:57.630276+00:00
-- url     : https://prove2.me/theorems/0d980344-8521-594a-a540-1993db4170b5
-- title:
--   Nat LESPf: Nat LES of
-- statement:
--   The Nat LESPf construction uses the Nat LES of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NatLESPf.lean#L26-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NatLESPf.lean#L26-L59

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_aa.hex_91.Def_Development_EtaleCohomology_KummerTheory_NatLESPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex Pretriangulated GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.NatLESPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.NatLESPf.NatLES_of (hD : DerDict) : NatLES := by sorry
