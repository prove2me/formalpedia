-- Prove2me | Theorems.hex_32.hex_b2.Thm_PPSLattice_FiniteCoins_finiteConstruction46_correct
-- name    : PPSLattice.FiniteCoins.finiteConstruction46_correct
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:58:03.778744+00:00
-- url     : https://prove2.me/theorems/32b270b4-f141-5873-8ed3-2387da96b6ce
-- title:
--   Perfect correctness of the finite-coin PPS construction
-- statement:
--   Whenever the validated parameters provide a strict guard interval and dominate the deterministic noise of the finite samplers, the actual finite-coin PPS Construction 4.6 recovers every valid payload for every authorized recipient with probability one.
-- source:
--   Construction 4.6 and Claim 4.10 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_47.hex_eb.Def_PPSLattice_PPS_Correct
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
import Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
import Theorems.hex_fc.hex_4b.Thm_PPSLattice_FiniteCoins_construction46_decode_guarded
import Theorems.hex_9b.hex_15.Thm_PPSLattice_memCircuit_eval_encvec
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem finiteConstruction46_correct (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Valid c) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N)
    (hBudget : ∀ lam N, 1 ≤ lam → 1 ≤ N →
      smudgeRadius (P.m lam N) (P.chit lam N) +
        (Nat.clog 2 N*P.m lam N)*P.m lam N*(2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N) :
    (finiteConstruction46 P K sC H F G).Correct := by sorry

end PPSLattice.FiniteCoins
