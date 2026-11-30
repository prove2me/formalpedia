-- Prove2me | Theorems.hex_36.hex_ee.Thm_PI_AmpOrbQuot_muN_smul
-- name    : PI.AmpOrbQuot.muN_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:48:38.316479+00:00
-- url     : https://prove2.me/theorems/36eeab4f-1ea2-5dfd-9fbd-44e8bc559e14
-- title:
--   Amp Orb Quot: mu N smul
-- statement:
--   The Amp Orb Quot construction uses the mu N smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpOrbQuot.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpOrbQuot.lean#L13-L16

import Definitions.hex_05.hex_80.Def_Formalism_PeriodIntegrals_AmpOrbQ
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
import Definitions.hex_d0.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon

theorem PI.AmpOrbQuot.muN_smul {k r : ℕ} (L : LocBessel k r) : L.μN = L.κN • haarLie (Nset k r) 1 := by sorry
