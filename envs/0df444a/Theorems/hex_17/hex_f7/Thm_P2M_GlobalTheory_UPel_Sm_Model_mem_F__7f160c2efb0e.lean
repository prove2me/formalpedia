-- Prove2me | Theorems.hex_17.hex_f7.Thm_P2M_GlobalTheory_UPel_Sm_Model_mem_F__7f160c2efb0e
-- name    : P2M_GlobalTheory_UPel_Sm_Model_mem_F__7f160c2efb0e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:50.277352+00:00
-- url     : https://prove2.me/theorems/17f75103-73c2-56cc-8dce-68b3a274c5eb
-- title:
--   P2 M Global Theory UPel Sm Model mem F  7f160c2efb0e: P2 M Global Theory UPel Sm Model mem F  7f160c2efb0e
-- statement:
--   The P2 M Global Theory UPel Sm Model mem F  7f160c2efb0e construction uses the P2 M Global Theory UPel Sm Model mem F  7f160c2efb0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L193-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KottwitzDimSignatureOneOne.lean#L193-L193

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMap
import Definitions.hex_da.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompAlt
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCompOfEq
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
variable (k : Type) [Field k]

theorem P2M_GlobalTheory_UPel_Sm_Model_mem_F__7f160c2efb0e (x : Fin 4 → k) : x ∈ F₄ k ↔ x 1 = 0 ∧ x 2 = 0 := by sorry

alias «GlobalTheory».«UPel».«Sm».«Model».«mem_F₄» := P2M_GlobalTheory_UPel_Sm_Model_mem_F__7f160c2efb0e
