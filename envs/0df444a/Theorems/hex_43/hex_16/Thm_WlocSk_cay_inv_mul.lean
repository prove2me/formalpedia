-- Prove2me | Theorems.hex_43.hex_16.Thm_WlocSk_cay_inv_mul
-- name    : WlocSk.cay_inv_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:33.169056+00:00
-- url     : https://prove2.me/theorems/4316b8cd-8154-4169-b0a8-dc5b24f20577
-- title:
--   Wloc Sk: cay inv mul
-- statement:
--   The Wloc Sk construction uses the cay inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/SigmaDecomposition.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/SigmaDecomposition.lean#L14-L15

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_ef.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SigmaDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Matrix
open scoped InnerProductSpace
open WlocSk
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem WlocSk.cay_inv_mul {P : Mat k r} (hP : IsUnit P) : P⁻¹ * P = 1 := by sorry
