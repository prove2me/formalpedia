-- Prove2me | Theorems.hex_43.hex_26.Thm_GlobalTheory_Core_Rk_dualH_muMax
-- name    : GlobalTheory.Core.Rk.dualH_muMax
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:59:46.697361+00:00
-- url     : https://prove2.me/theorems/43262315-3eb4-5b23-86bd-691c2950fdc6
-- title:
--   Rk: dual H mu Max
-- statement:
--   The Rk construction uses the dual H mu Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L106-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L106-L106

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module

theorem GlobalTheory.Core.Rk.dualH_muMax {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K) : (dualH A).muMax = A.muMaxDual := by sorry
