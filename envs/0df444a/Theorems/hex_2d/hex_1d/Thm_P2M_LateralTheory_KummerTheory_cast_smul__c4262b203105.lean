-- Prove2me | Theorems.hex_2d.hex_1d.Thm_P2M_LateralTheory_KummerTheory_cast_smul__c4262b203105
-- name    : P2M_LateralTheory_KummerTheory_cast_smul__c4262b203105
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:13:48.895797+00:00
-- url     : https://prove2.me/theorems/2d1dbd1d-466c-5d06-b2b5-29b2f32b8727
-- title:
--   P2 M Lateral Theory Kummer Theory cast smul  c4262b203105: P2 M Lateral Theory Kummer Theory cast smul  c4262b203105
-- statement:
--   The P2 M Lateral Theory Kummer Theory cast smul  c4262b203105 construction uses the P2 M Lateral Theory Kummer Theory cast smul  c4262b203105 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L49-L51

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_ea.hex_bf.Def_Development_EtaleCohomology_KummerTheory_StalkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.KummerTheory

theorem P2M_LateralTheory_KummerTheory_cast_smul__c4262b203105 (q : ℕ) {E : Spc} {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (t : ZMod q) (x : Ht q E n i) :
    (t • x).cast h1 h2 = t • x.cast h1 h2 := by sorry

alias «LateralTheory».«KummerTheory».«cast_smul'» := P2M_LateralTheory_KummerTheory_cast_smul__c4262b203105
