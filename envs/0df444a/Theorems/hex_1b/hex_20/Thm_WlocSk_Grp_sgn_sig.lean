-- Prove2me | Theorems.hex_1b.hex_20.Thm_WlocSk_Grp_sgn_sig
-- name    : WlocSk.Grp.sgn_sig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:22:12.324343+00:00
-- url     : https://prove2.me/theorems/1b20c134-3481-58d6-9256-b0d0a665cd45
-- title:
--   Grp: sgn sig
-- statement:
--   The Grp construction uses the sgn sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/Unfold.lean#L28-L32

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_72.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_Unfold
import Theorems.hex_b9.hex_5d.Thm_Formalism_QuantumDeterminants_GBasic_sgn_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas
open scoped ENNReal
open WlocSk
open WlocSk.Grp

theorem WlocSk.Grp.sgn_sig (k r : ℕ) (i : Fin (2 * r + k + 1)) : sgn k r (sig k r i) = sgn k r i := by sorry
