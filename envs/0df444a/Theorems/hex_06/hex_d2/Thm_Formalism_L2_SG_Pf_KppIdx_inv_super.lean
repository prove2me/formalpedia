-- Prove2me | Theorems.hex_06.hex_d2.Thm_Formalism_L2_SG_Pf_KppIdx_inv_super
-- name    : Formalism.L2.SG.Pf.KppIdx.inv_super
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:13:30.890569+00:00
-- url     : https://prove2.me/theorems/06d2c0a5-005f-5f88-b057-7decda37f9d9
-- title:
--   Kpp Idx: inv super
-- statement:
--   The Kpp Idx construction uses the inv super property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L52-L68

import Mathlib
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem Formalism.L2.SG.Pf.KppIdx.inv_super {N N' : Matrix (Fin r) (Fin r) (ZMod g)} (hJ : JPred kk s N) (hJ' : JPred kk s N')
    (h1 : N * N' = 1) (i : ℕ) (hi : i + 1 < r) : entN N' i (i + 1) = -entN N i (i + 1) := by sorry
