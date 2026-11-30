-- Prove2me | Theorems.hex_37.hex_be.Thm_WlocSk_UnitaryRepLocal_eq_blockW
-- name    : WlocSk.UnitaryRepLocal.eq_blockW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:13.637253+00:00
-- url     : https://prove2.me/theorems/37be3bbe-94c4-4e45-a1d3-29f434d8b399
-- title:
--   Unitary Rep Local: eq block W
-- statement:
--   The Unitary Rep Local construction uses the eq block W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/RepresentationUnitary.lean#L100-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/RepresentationUnitary.lean#L100-L139

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Definitions.hex_12.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_RepresentationUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open WlocSk WlocSk.UnitaryRepLocal
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem WlocSk.UnitaryRepLocal.eq_blockW {c : Mx k r} (hc : c ∈ UH (Hpk k r))
    (hfix : ∀ l, ¬ inB k r l → c *ᵥ bvec l = bvec l) : c = blockW k r (ub c) := by sorry
