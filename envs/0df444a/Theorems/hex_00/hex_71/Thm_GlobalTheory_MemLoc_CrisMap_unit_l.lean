-- Prove2me | Theorems.hex_00.hex_71.Thm_GlobalTheory_MemLoc_CrisMap_unit_l
-- name    : GlobalTheory.MemLoc.CrisMap.unit_l
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:18:00.606667+00:00
-- url     : https://prove2.me/theorems/00716b8a-bc43-508e-990a-ceaa6482ab31
-- title:
--   Cris Map: unit l
-- statement:
--   The Cris Map construction uses the unit l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCrisP.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCrisP.lean#L20-L24

import Mathlib
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_bd.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfKernelPowerClosed
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_8f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCrisP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.CrisMap
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.MemLoc.CrisMap.unit_l (n : ℕ) : IsUnit ((l : ℕ) : Per.AinfP l ⧸ Per.kerP l ^ n) := by sorry
