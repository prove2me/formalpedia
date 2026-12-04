-- Prove2me | Theorems.hex_1d.hex_45.Thm_Formalism_L2_SG_Pf_KppIdx_dN_sq
-- name    : Formalism.L2.SG.Pf.KppIdx.dN_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:07:41.866054+00:00
-- url     : https://prove2.me/theorems/1d45db64-6c5e-5745-b4f1-233f1ca8d4a2
-- title:
--   Kpp Idx: d N sq
-- statement:
--   The Kpp Idx construction uses the d N sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L74-L76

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

theorem Formalism.L2.SG.Pf.KppIdx.dN_sq (ob : Bool) (j : ℕ) : dN (g := g) s kk ob j * dN s kk ob j = 1 := by sorry
