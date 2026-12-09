-- Prove2me | Theorems.hex_37.hex_32.Thm_PPSLattice_pps_construction46_security_of_hybrid_reductions
-- name    : PPSLattice.pps_construction46_security_of_hybrid_reductions
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:00:45.594146+00:00
-- url     : https://prove2.me/theorems/37320b0e-3352-5845-971f-5f26fa0d6530
-- title:
--   Composition of both exact adaptive PPS hybrid chains
-- statement:
--   The three precisely stated computational transitions imply mode indistinguishability and payload hiding for the exact Construction 4.6. Every other hybrid edge is discharged.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26.

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Theorems.hex_f1.hex_f9.Thm_PPSLattice_construction46_nonce_abort_negligible
import Theorems.hex_d1.hex_e4.Thm_PPSLattice_pps_key_challenge_endpoint_laws
import Theorems.hex_20.hex_e0.Thm_PPSLattice_pps_hybrid2_eq_hybrid3_of_valid
import Theorems.hex_a3.hex_ff.Thm_PPSLattice_pps_hybrid34_endpoint_laws
import Theorems.hex_83.hex_26.Thm_PPSLattice_pps_hybrid4_hybrid5_negligible
import Theorems.hex_ac.hex_23.Thm_PPSLattice_ppsHybrid56_lwe_coupling
import Theorems.hex_c3.hex_bc.Thm_PPSLattice_pps_hybrid6_hybrid7_negligible
import Theorems.hex_75.hex_86.Thm_PPSLattice_pps_hybrid7_hybrid8
import Theorems.hex_07.hex_df.Thm_PPSLattice_pps_hybrid8_hybrid9_negligible
import Theorems.hex_9e.hex_c3.Thm_PPSLattice_pps_hybrid9_eq_hybrid10_of_valid
import Theorems.hex_a6.hex_9f.Thm_PPSLattice_ppsGame_advantage_eq_half

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem pps_construction46_security_of_hybrid_reductions
    (P : Params) (c : ℕ) (hP : P.Valid c) (hStrong : P.StrongSmudge c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Valid c) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (hSEPRF : ∀ (payload secret : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam true))
        (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam false)))
    (hGarb : ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (ppsHybrid34 P K sC H F G payload false A) (ppsHybrid34 P K sC H F G payload true A))
    (hLWE : ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (fun lam => ppsHybrid56LWE P K sC H F G payload A lam true)
        (fun lam => ppsHybrid56LWE P K sC H F G payload A lam false)) :
    (construction46 P K sC H F G).ModeInd ∧ (construction46 P K sC H F G).PayloadHiding := by sorry

end PPSLattice
