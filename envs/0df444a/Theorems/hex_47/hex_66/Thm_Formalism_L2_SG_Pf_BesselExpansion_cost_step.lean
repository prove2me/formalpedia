-- Prove2me | Theorems.hex_47.hex_66.Thm_Formalism_L2_SG_Pf_BesselExpansion_cost_step
-- name    : Formalism.L2.SG.Pf.BesselExpansion.cost_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:03.299423+00:00
-- url     : https://prove2.me/theorems/4766a8b3-4657-5728-93b5-9b345303eb4a
-- title:
--   Bessel Expansion: cost step
-- statement:
--   The Bessel Expansion construction uses the cost step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L191-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BesselExpansion.lean#L191-L205

import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}

theorem Formalism.L2.SG.Pf.BesselExpansion.cost_step {b C Ch CA G : ℝ} {A e r : ℕ} (hb2 : 2 ≤ b) (hCh : 0 ≤ Ch) (he : 4 ≤ e)
    (hA : (A : ℝ) ≤ CA * ((2 * r + 2 : ℕ) : ℝ) ^ 2) :
    b ^ (C * ((2 * r + 2 : ℕ) : ℝ) ^ e) * (((b ^ (3 + Ch)) ^ ((2 * r + 2) ^ 2)) ^ A * max 1 (1 / G) ^ A) ≤
      b ^ ((C + (3 + Ch) * CA) * ((2 * r + 2 : ℕ) : ℝ) ^ e) * max 1 (1 / G) ^ A := by sorry
