-- Prove2me | Theorems.hex_07.hex_df.Thm_PPSLattice_pps_hybrid8_hybrid9_negligible
-- name    : PPSLattice.pps_hybrid8_hybrid9_negligible
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:21:30.282956+00:00
-- url     : https://prove2.me/theorems/07dfe0a2-4466-5f42-b109-59d0a7ed71ff
-- title:
--   Negligible adaptive distance from Hybrid 8 to Hybrid 9
-- statement:
--   In either exact adaptive experiment, replacing the garbling of the four uniformly drawn but encoded blocks by a fresh independently uniform garbled word changes the output law negligibly.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, Remark 4.9 and Lemma 4.22.

import Definitions.hex_34.hex_84.Def_PPSLattice_FourBlockHybridOutput
import Definitions.hex_c5.hex_22.Def_PPSLattice_UniformKeyHybrids
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem pps_hybrid8_hybrid9_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) :
    NoisyOWMPC.Negligible fun lam =>
      |((ppsMiddleHybrid P K sC H F G payload A lam
          (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)) true).toReal -
        ((ppsHybrid910 P K sC H F G payload false A lam) true).toReal| := by sorry

end PPSLattice
