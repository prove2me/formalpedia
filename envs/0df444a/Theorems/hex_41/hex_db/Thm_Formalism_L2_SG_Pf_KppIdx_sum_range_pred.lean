-- Prove2me | Theorems.hex_41.hex_db.Thm_Formalism_L2_SG_Pf_KppIdx_sum_range_pred
-- name    : Formalism.L2.SG.Pf.KppIdx.sum_range_pred
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:09:57.132429+00:00
-- url     : https://prove2.me/theorems/41dbe5ea-1710-5a56-82b7-8888bd863698
-- title:
--   Kpp Idx: sum range pred
-- statement:
--   The Kpp Idx construction uses the sum range pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L126-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L126-L132

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppIdx
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsKpp
variable {s kk r : ℕ}
variable {g : ℕ}

theorem Formalism.L2.SG.Pf.KppIdx.sum_range_pred (f : ℕ → ZMod g) (n : ℕ) :
    ∑ a ∈ range n, (if a + 1 < n then f a else 0) = ∑ a ∈ range (n - 1), f a := by sorry
