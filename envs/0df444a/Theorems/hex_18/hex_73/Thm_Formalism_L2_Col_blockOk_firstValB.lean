-- Prove2me | Theorems.hex_18.hex_73.Thm_Formalism_L2_Col_blockOk_firstValB
-- name    : Formalism.L2.Col.blockOk_firstValB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:05.705235+00:00
-- url     : https://prove2.me/theorems/18738327-c494-5a54-94ac-5585e28a2ddf
-- title:
--   Col: block Ok first Val B
-- statement:
--   The Col construction uses the block Ok first Val B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L643-L652
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L643-L652

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
open Polynomial
variable {L : Type} [Field L]
variable {Pl : Type}

theorem Formalism.L2.Col.blockOk_firstValB {K Pl : Type} [Field K] [CharZero K] {m : ℕ} (muV : Fin m → Pl → Kˣ) {q : Pl → ℕ}
    (r : ℕ) {t : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hq : ∀ P, q P ≠ 0) :
    BlockOk t (List.ofFn fun j : Fin m => fun P => firstValB (muV j) q r m t P) := by sorry
