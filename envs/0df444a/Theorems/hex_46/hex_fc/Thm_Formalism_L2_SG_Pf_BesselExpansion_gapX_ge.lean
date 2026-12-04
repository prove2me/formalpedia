-- Prove2me | Theorems.hex_46.hex_fc.Thm_Formalism_L2_SG_Pf_BesselExpansion_gapX_ge
-- name    : Formalism.L2.SG.Pf.BesselExpansion.gapX_ge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:36:31.772027+00:00
-- url     : https://prove2.me/theorems/46fc04d9-5b5e-5679-8d09-eac632ad7b55
-- title:
--   Bessel Expansion: gap X ge
-- statement:
--   The Bessel Expansion construction uses the gap X ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L247-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/UniformTheoremBOfLocalFrame.lean#L247-L260

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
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

theorem Formalism.L2.SG.Pf.BesselExpansion.gapX_ge (r k : ℕ) : ((2 * r + 2 : ℕ) : ℝ) ^ 3 ≤ ((2 * r + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
    (((3 * (r + 1) : ℕ) : ℝ) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3) := by sorry
