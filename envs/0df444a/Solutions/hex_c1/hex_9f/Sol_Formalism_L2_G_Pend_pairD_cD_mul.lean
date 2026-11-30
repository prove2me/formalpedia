-- Prove2me | solution 1 for Formalism.L2.G.Pend.pairD_cD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:06.899668+00:00
-- url     : https://prove2.me/submissions/ae4c9696-ddb0-4ddf-ae3e-bbd5a167c09b

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution (c : Kc) (Q : DA X Kc j) (f : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j (cD X Kc j c * Q) f = c • pairD X Kc j Q f := by
  rw [pairD_eq X Kc j (cD X Kc j c * Q) f Q.support (fun n hn => by
    rw [MvPolynomial.mem_support_iff] at hn ⊢
    intro h0
    apply hn
    show MvPolynomial.coeff n (MvPolynomial.C _ * Q) = 0
    rw [MvPolynomial.coeff_C_mul, h0, mul_zero])]
  unfold pairD
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : MvPolynomial.coeff n (cD X Kc j c * Q) = c • MvPolynomial.coeff n Q := by
    show MvPolynomial.coeff n (MvPolynomial.C _ * Q) = _
    rw [MvPolynomial.coeff_C_mul, Algebra.smul_def]
  rw [h1, smul_comm]
end Formalism.L2.G.Pend
