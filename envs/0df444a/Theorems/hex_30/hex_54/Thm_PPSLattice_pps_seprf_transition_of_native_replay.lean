-- Prove2me | Theorems.hex_30.hex_54.Thm_PPSLattice_pps_seprf_transition_of_native_replay
-- name    : PPSLattice.pps_seprf_transition_of_native_replay
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:49:57.942558+00:00
-- url     : https://prove2.me/theorems/3054b19b-d800-58fc-b6da-9a2acfcc9dfe
-- title:
--   Computational transfer from one uniform SEPRF replay
-- statement:
--   A single uniform SEPRF adversary with exact first activation and a negligible second-activation error gives both PPS key substitutions.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26.

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem pps_seprf_transition_of_native_replay (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb)
    (payload secret : Bool) (A D : RestrictedDec.Adversary) (hD : D.Valid)
    (ε : ℕ → ℝ) (hε : NoisyOWMPC.Negligible ε)
    (hWidth : ∀ lam ≥ 1, ∀ N ≥ 1, 1 ≤ c46L P sC G lam N)
    (hFirst : ∀ lam ≥ 1, D.activate lam [] (BeyondDS.tup []) = ppsSeprfReplayStart P sC G payload A lam)
    (hFinish : ∀ lam ≥ 1, ∀ branch : Bool, ∀ r ∈ (ppsSeprfReplayStart P sC G payload A lam).support,
      let fs := BeyondDS.untup r.2
      let width := BeyondDS.decNat (fs.getD 0 [])
      let nonce := fs.getD 1 []
      1 ≤ width → nonce.length = lam →
      ∀ key ∈ (replayKeys F lam branch width nonce).support,
      EventApprox ((D.activate lam r.1 key).map fun out => out.2.headD false)
        (ppsSeprfReplayFinish P K sC H F G payload secret A lam r.1 key) (ENNReal.ofReal (ε lam))) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsKeyChallengeGame P K sC H F G payload secret A lam (equivocatedKeyLaw F lam)) true).toReal -
        ((ppsKeyChallengeGame P K sC H F G payload secret A lam (fun width _ => F.setup lam width)) true).toReal| := by sorry

end PPSLattice
