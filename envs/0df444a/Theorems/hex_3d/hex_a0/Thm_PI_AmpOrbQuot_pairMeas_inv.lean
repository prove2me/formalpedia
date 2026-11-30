-- Prove2me | Theorems.hex_3d.hex_a0.Thm_PI_AmpOrbQuot_pairMeas_inv
-- name    : PI.AmpOrbQuot.pairMeas_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:41:16.123216+00:00
-- url     : https://prove2.me/theorems/3da0e439-7f89-4fd3-92d1-5b965f9ff50b
-- title:
--   Amp Orb Quot: pair Meas inv
-- statement:
--   The Amp Orb Quot construction uses the pair Meas inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L136-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/MeasurableStabActOne.lean#L136-L160

import Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
import Definitions.hex_04.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_MeasurableStabActOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}

theorem PI.AmpOrbQuot.pairMeas_inv (L : LocBessel k r) [SFinite L.μN]
    (hN : ∀ s ∈ Nset k r, L.μN.map (lmulM s) = L.μN)
    {g a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ RStab k r g) :
    (pairMeas L).map (stabAct g a) = pairMeas L := by sorry
