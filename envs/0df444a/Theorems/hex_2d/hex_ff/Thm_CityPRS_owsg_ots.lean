-- Prove2me | Theorems.hex_2d.hex_ff.Thm_CityPRS_owsg_ots
-- name    : CityPRS.owsg_ots
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:49.754252+00:00
-- url     : https://prove2.me/theorems/2dff2c29-fdd2-5b0b-98ed-cc14a1ec7a0a
-- title:
--   One-way state generators imply one-time signatures with quantum public keys
-- statement:
--   Let $G$ be a state generator with keys $K$ and pure states $\varphi_k$. The Lamport-style one-time signature for one-bit messages has secret key $(k_0,k_1)$, quantum public key $\varphi_{k_0}^{\otimes T}\otimes\varphi_{k_1}^{\otimes T}$, and signature $k_b$ on $b$; a signature $\sigma$ on $b$ is accepted by projecting a fresh copy of $\varphi_{k_b}$ onto $\varphi_\sigma$. A forger applies a trace-preserving instrument to the public key, whose outcome $b$ is the message it asks to have signed, receives $k_b$, and measures a POVM whose outcome is its forgery on $1-b$.
--
--   For every such forger $F$, the fixed reduction $\mathrm{otsInv}(F)$ is a POVM inverter on $T$ copies, and
--   $$\mathrm{Adv}^{\mathrm{ots}}_G(F)\;\le\;2\,\mathrm{Adv}^{\mathrm{owsg}}_{G,T}(\mathrm{otsInv}(F)).$$
--   On a challenge $\varphi_k^{\otimes T}$, the reduction samples $\tilde k$ and a bit $\beta$, puts $\varphi_{\tilde k}^{\otimes T}$ in slot $\beta$ and the challenge in slot $1-\beta$, answers the forger's query with $\tilde k$ if it asks for $\beta$ (otherwise it gives up), and outputs the forgery.
-- source:
--   Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369 (OWSG ⇒ one-time signatures with quantum public keys)

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

namespace CityPRS

open scoped BigOperators Matrix ComplexOrder

/-- **OWSG ⇒ one-time signatures with quantum public keys** (Morimae–Yamakawa, CRYPTO 2022,
Lamport construction). For a valid state generator `G` and every valid one-time forger `F`
receiving `T` copies of each public-key state, the fixed reduction `otsInv G F` is a `T`-copy
POVM inverter and `otsAdv G F ≤ 2 · owsgAdv G T (otsInv G F)`. -/
theorem owsg_ots {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {d T : ℕ}
    (G : StateGen K d) (hG : G.IsValid) (F : OTSForger K d T) (hF : F.IsValid) :
    IsPOVM (otsInv G F) ∧ otsAdv G F ≤ 2 * owsgAdv G T (otsInv G F) := by
  sorry

end CityPRS
