-- Prove2me | Theorems.hex_1d.hex_05.Thm_CliffordCert_Optimal_LB_depolarized_protocol
-- name    : CliffordCert.Optimal.LB.depolarized_protocol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:19.258578+00:00
-- url     : https://prove2.me/theorems/1d05ca8f-5238-55ce-a115-b2a526730a01
-- title:
--   Depolarizing the encoders changes acceptance by at most $m\eta$
-- statement:
--   Let a protocol in the model of Eq. (15) have $m$ encoders $\Phi_1,\dots,\Phi_m$ (quantum channels with output dimension $r$) and acceptance effect $E$, and let $0<\eta\le1$. Replace every encoder by its depolarized version
--   $$\Phi_j^{\eta}(X)=(1-\eta)\Phi_j(X)+\eta\operatorname{Tr}(X)\frac{I_r}{r}$$
--   and keep the same effect. The new protocol is again a protocol in the model, every encoder output of a state is positive definite, and for every state $\rho$ the acceptance probabilities satisfy
--   $$\big|p^{\eta}(\rho)-p(\rho)\big|\le m\,\eta.$$
--
--   This regularization lets the lower-bound argument invert encoder outputs while changing the protocol's behaviour on every state by an arbitrarily small amount.
-- source:
--   Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, §A.2, Eq. (15) (model) and Chen–Doosti–Sweke–Wadhwa, Distributed Quantum Property Testing with Quantum Carrier Pigeons, arXiv:2609.08864, proof of Theorem 5.8

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem LB.depolarized_protocol {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Nonempty J] {m : ℕ} (P : Protocol I J m) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ P' : Protocol I J m, P'.effect = P.effect ∧
      (∀ j ρ, IsState ρ → (P'.encoder j ρ).PosDef) ∧
      ∀ ρ, IsState ρ → |acceptance P' ρ - acceptance P ρ| ≤ m * η := by sorry
end CliffordCert.Optimal
