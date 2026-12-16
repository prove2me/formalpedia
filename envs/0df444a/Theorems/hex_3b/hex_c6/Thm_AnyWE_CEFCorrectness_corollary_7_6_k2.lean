-- Prove2me | Theorems.hex_3b.hex_c6.Thm_AnyWE_CEFCorrectness_corollary_7_6_k2
-- name    : AnyWE.CEFCorrectness.corollary_7_6_k2
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T23:42:18.585556+00:00
-- url     : https://prove2.me/theorems/3bc62911-83ed-50f6-874e-dedf75cd6e45
-- title:
--   Corollary 7.6: premise bound k = 2 branch
-- statement:
--   Corollary 7.6 for the fixed Logical Inference premise bound $k=2$: the
--   constructed scheme `WE'` has $\ell$-CEF proofs of correctness and
--   circuit-sampler CEF proofs of correctness.
-- source:
--   Corollary 7.6 (p. 64; formal Theorem 1.3) from *SNARGs from any Witness Encryption, and More*; case split of the premise bound k into k=2 and k>=3.

import Mathlib
import Definitions.hex_45.hex_02.Def_AnyWE_CEFCorrectness_WEPrime
import Definitions.hex_ae.hex_f3.Def_AnyWE_CEFCorrectness_CorrectnessProofs

namespace AnyWE.CEFCorrectness

open GateNIZK Correctness

theorem corollary_7_6_k2 (hk : 2 ≤ 2)
    (n m : ℕ → ℕ) (hn : IsPoly n) (hm : IsPoly m)
    (RC : ∀ lam, Circuit (n lam + m lam) 1) (hRC_wf : ∀ lam, (RC lam).WF)
    (hRC_poly : PolyFamily (a := fun lam => n lam + m lam) (b := fun _ => 1) RC)
    (Com : Commitment) (hCom : Com.IsCommitment) (G : PRG) (hG : G.IsSecure)
    (NIWI : NIWIScheme (orGateRel n m RC Com G)) (hNIWI : NIWI.IsNIWI)
    (WE : WEScheme (nizkRel n m RC Com G NIWI)) (hWE : WE.IsWE)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    HasLCEFProofs RC (WEPrime.scheme n m RC Com G NIWI WE) 2 (fun _ => ℓ) ∧
      HasLSamplerCEFProofs RC (WEPrime.scheme n m RC Com G NIWI WE) 2 (fun _ => ℓ) := by
  sorry

end AnyWE.CEFCorrectness
