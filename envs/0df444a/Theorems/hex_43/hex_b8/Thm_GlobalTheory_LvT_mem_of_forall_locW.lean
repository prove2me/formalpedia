-- Prove2me | Theorems.hex_43.hex_b8.Thm_GlobalTheory_LvT_mem_of_forall_locW
-- name    : GlobalTheory.LvT.mem_of_forall_locW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:48:45.9498+00:00
-- url     : https://prove2.me/theorems/43b82094-a45e-56d2-8a94-50e7f27e3d49
-- title:
--   Lv T: mem of forall loc W
-- statement:
--   The Lv T construction uses the mem of forall loc W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSmulMemOfMemLocW.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSmulMemOfMemLocW.lean#L41-L54

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
import Definitions.hex_79.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSmulMemOfMemLocW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)

theorem GlobalTheory.LvT.mem_of_forall_locW (D : D7) {V : Type} [AddCommGroup V] [Module D.what₂.LL V]
    [Module (𝓞 D.what₂.LL) V] [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] (L : Submodule (𝓞 D.what₂.LL) V) {x : V}
    (hx : ∀ w, x ∈ locW D.what₂.places w L) : x ∈ L := by sorry
