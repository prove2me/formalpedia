-- Prove2me | Theorems.hex_1e.hex_39.Thm_Formalism_L2_SG_Pf_KppIdx_phi_key
-- name    : Formalism.L2.SG.Pf.KppIdx.phi_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:11.072489+00:00
-- url     : https://prove2.me/theorems/1e3926ac-a847-5503-91a9-fd5e94df9355
-- title:
--   Kpp Idx: phi key
-- statement:
--   The Kpp Idx construction uses the phi key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L142-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppIdx.lean#L142-L222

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

theorem Formalism.L2.SG.Pf.KppIdx.phi_key (hr : r = kk + 2 * s + 1) (ob : Bool) {N N' : Matrix (Fin r) (Fin r) (ZMod g)}
    (hinv : ∀ i, i + 1 < r → entN N' i (i + 1) = -entN N i (i + 1)) :
    phiJ kk s (dM s kk ob * N * dM s kk ob) =
      (∑ a ∈ range s, (if a + 1 < s then entN N a (a + 1) + entN N' (s + kk + 1 + (s - 2 - a)) (s + kk + 1 + (s - 1 - a))
        else entN N a (s + kk) - entN N' (s + kk) (s + kk + 1))) +
      ∑ i ∈ range kk, (if i + 1 < kk then (if ob then entN N (s + i) (s + i + 1)
        else entN N' (s + (kk - 2 - i)) (s + (kk - 1 - i))) else 0) := by sorry
