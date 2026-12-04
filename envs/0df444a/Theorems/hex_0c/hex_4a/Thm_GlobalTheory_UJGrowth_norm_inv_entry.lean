-- Prove2me | Theorems.hex_0c.hex_4a.Thm_GlobalTheory_UJGrowth_norm_inv_entry
-- name    : GlobalTheory.UJGrowth.norm_inv_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:50.791803+00:00
-- url     : https://prove2.me/theorems/0c4a2f99-b7a2-53df-b670-6c1fae56ac7b
-- title:
--   UJGrowth: norm inv entry
-- statement:
--   The UJGrowth construction uses the norm inv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryJHaarEntryBoundedPolynomialGrowth.lean#L49-L54

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJHaarEntryBoundedPolynomialGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open scoped Matrix
open GlobalTheory GlobalTheory.UJGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.UJGrowth.norm_inv_entry (g : Formalism.REAL.UJ ε) (i j : Fin n) :
    ‖Formalism.MainNotions.S.uMat g⁻¹ i j‖ = ‖Formalism.MainNotions.S.uMat g j i‖ := by sorry
