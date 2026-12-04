-- Prove2me | Theorems.hex_31.hex_60.Thm_Formalism_L2_SG_Pf_KppIdx_wI_val
-- name    : Formalism.L2.SG.Pf.KppIdx.wI_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:07:46.893572+00:00
-- url     : https://prove2.me/theorems/31601027-4d3d-50ca-b4a6-767d44dd1e2c
-- title:
--   Kpp Idx: w I val
-- statement:
--   The Kpp Idx construction uses the w I val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L31-L31

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
import Theorems.hex_97.hex_74.Thm_Formalism_L2_SG_Pf_WFL_wI_val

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

theorem Formalism.L2.SG.Pf.KppIdx.wI_val (hr : r = kk + 2 * s + 1) (i : Fin kk) : (wI hr i).1 = s + i.1 := by sorry

attribute [defeq] Formalism.L2.SG.Pf.KppIdx.wI_val
