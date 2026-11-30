-- Prove2me | solution 1 for GlobalTheory.K5.Dense.tau_pow_qq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:13.920964+00:00
-- url     : https://prove2.me/submissions/aa278d0c-8100-48b3-9684-ad05bedaf786

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_e2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricGaloisDenseTauPowMulFixingQRoots
import Theorems.hex_2a.hex_dc.Thm_GlobalTheory_K5_Dense_isAlgZp_zeta
import Theorems.hex_cb.hex_4b.Thm_GlobalTheory_K5_Dense_ggeo_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Dense
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.Dense
theorem _root_.solution (T : Tower p Ω) {τ : Gal p Ω} (hτ : τ ∈ Ggeo p Ω)
    (hτq : ∀ n, τ (T.qq n) = T.ζ n * T.qq n) (n s : ℕ) :
    (τ ^ s) (T.qq n) = T.ζ n ^ s * T.qq n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hτq, map_mul, ih,
      ggeo_apply ((Ggeo p Ω).pow_mem hτ s) (isAlgZp_zeta T n), pow_succ]
    ring
end GlobalTheory.K5.Dense
