-- Prove2me | Theorems.hex_41.hex_da.Thm_Formalism_L2_SG_Pf_KppIdx_zI_val
-- name    : Formalism.L2.SG.Pf.KppIdx.zI_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:07:45.900496+00:00
-- url     : https://prove2.me/theorems/41dad3ea-13ba-53a6-949f-59d1cd92fc0f
-- title:
--   Kpp Idx: z I val
-- statement:
--   The Kpp Idx construction uses the z I val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L32-L32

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

theorem Formalism.L2.SG.Pf.KppIdx.zI_val (hr : r = kk + 2 * s + 1) : (zI hr).1 = s + kk := by sorry

attribute [defeq] Formalism.L2.SG.Pf.KppIdx.zI_val
