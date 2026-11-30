-- Prove2me | Theorems.hex_25.hex_9b.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_exists_prim
-- name    : LateralTheory.KummerTheory.PrimitiveRootTorsion.exists_prim
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:35:50.065056+00:00
-- url     : https://prove2.me/theorems/259bf079-13ce-5dae-8f03-3869501006e2
-- title:
--   Primitive Root Torsion: exists prim
-- statement:
--   The Primitive Root Torsion construction uses the exists prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L75-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PrimTorsPf.lean#L75-L94

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PrimitiveRootTorsion

theorem LateralTheory.KummerTheory.PrimitiveRootTorsion.exists_prim {q : ℕ} [NeZero q] {B : Type} [CommRing B] [HenselianLocalRing B]
    [IsSepClosed (ResidueField B)] (hq : IsUnit (q : B)) : Nonempty (Prim q B) := by sorry
