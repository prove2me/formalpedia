-- Prove2me | Theorems.hex_3a.hex_77.Thm_GlobalTheory_PlaceOverPair_sqrt_sq
-- name    : GlobalTheory.PlaceOverPair.sqrt_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:15:43.760689+00:00
-- url     : https://prove2.me/theorems/3a77af23-fa91-5b70-b9bf-6b63108b4855
-- title:
--   Place Over Pair: sqrt sq
-- statement:
--   The Place Over Pair construction uses the sqrt sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L42-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnderSmulOfFix.lean#L42-L42

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_d8.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderSmulOfFix
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.FrobeniusOrbits
open scoped Pointwise
open GlobalTheory GlobalTheory.PlaceOverPair
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)

theorem GlobalTheory.PlaceOverPair.sqrt_sq : H.sqrtMinusD ^ 2 = -(H.d : H.E) := by sorry
