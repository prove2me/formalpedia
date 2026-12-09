-- Prove2me | Theorems.hex_20.hex_e0.Thm_PPSLattice_pps_hybrid2_eq_hybrid3_of_valid
-- name    : PPSLattice.pps_hybrid2_eq_hybrid3_of_valid
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:29:26.188663+00:00
-- url     : https://prove2.me/theorems/20e09d45-1ee9-53b3-8f8d-996f4a3033d8
-- title:
--   Equality of the exact PPS Hybrids 2 and 3
-- statement:
--   The two full adaptive games that differ by early or late challenge garbling and key derivation have identical output laws under the mission's exact hypotheses for positive security parameter.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, Lemma 4.16 and Theorem 4.26.

import Definitions.hex_b9.hex_ad.Def_PPSLattice_LateGarblingHybrids
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem pps_hybrid2_eq_hybrid3_of_valid (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (hLam : 1 ≤ lam) :
    ppsHybrid23 P K sC H F G payload false A lam =
      ppsHybrid23 P K sC H F G payload true A lam := by sorry

end PPSLattice
