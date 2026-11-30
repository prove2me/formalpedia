-- Prove2me | Theorems.hex_44.hex_dc.Thm_LateralTheory_KummerTheory_extOne_pf
-- name    : LateralTheory.KummerTheory.extOne_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:14:00.040232+00:00
-- url     : https://prove2.me/theorems/44dcec08-836d-5e44-a050-08ef5570284f
-- title:
--   Kummer Theory: ext One pf
-- statement:
--   The Kummer Theory construction uses the ext One pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/StalkPf.lean#L64-L71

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

theorem LateralTheory.KummerTheory.extOne_pf : ExtOne := by sorry
