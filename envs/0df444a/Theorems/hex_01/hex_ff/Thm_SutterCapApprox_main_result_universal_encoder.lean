-- Prove2me | Theorems.hex_01.hex_ff.Thm_SutterCapApprox_main_result_universal_encoder
-- name    : SutterCapApprox.main_result_universal_encoder
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:45.823569+00:00
-- url     : https://prove2.me/theorems/01ff8118-00c4-5673-b61e-b45fbf7d6cda
-- title:
--   Main result (corrected: (2) read as (21)/(22)): the Holevo capacity equals the capacity of the universal-encoder cq channel, $C_X(\Phi)=C_{cq}(\Phi\circ E)$
-- statement:
--   Let $N\ge2$, $M\ge1$ and $\Phi:M_N(\mathbb C)\to M_M(\mathbb C)$ a quantum channel. With the universal encoder $E:R\ni r\mapsto|r\rangle\langle r|$ of Remark 4.1 on $R=[0,\pi]^{N-2}\times[0,2\pi]\times[0,\pi]^{N-1}\subset\mathbb R^{2N-2}$, the quantum channel becomes the cq channel $W:R\ni r\mapsto\Phi(E(r))=:\sigma_r$ with a continuous bounded input alphabet, and $C_{cq}(W)=C_X(\Phi)$:
--   $$C_X(\Phi)=\sup_{\mu\in P(R)}\Big[H\Big(\int_R\sigma_r\,d\mu(r)\Big)-\int_RH(\sigma_r)\,d\mu(r)\Big]=\sup_{p\in D(R)}\Big[H\Big(\int_R\sigma_rp(r)\,dr\Big)-\int_Rp(r)H(\sigma_r)\,dr\Big],$$
--   where $C_X(\Phi)=\sup_{\{p_i,\rho_i\}}H(\sum_ip_i\Phi(\rho_i))-\sum_ip_iH(\Phi(\rho_i))$ (41) over finite ensembles of density matrices, the middle expression is the cq capacity (21) without input constraint and the right one the density form (22).
--
--   Differences from the source:
--   - correction: 'C_cq(W) … as defined in (2)' → C_cq(W) as defined in Section 3, both (21) (probability measures on R) and (22) (densities on R); reason: typo: (2) is the discrete-input capacity, while W has the continuous input alphabet R; the text says the approximation 'can be done as explained in Section 3'. Excluded cases: none
--   - encoding: C_cq(W) without input constraint → cost s = 0 and budget S = 0 in (21), (22); reason: ⟨p, 0⟩ = 0 ≤ 0 for every p
--   - encoding: suprema in (21), (22), (41) → EReal suprema; reason: all are finite for a channel; no junk values
--   - encoding: P(R): Borel probability measures on R → probability measures on ℝ^{2N−2} carried by R; reason: same objects
--   - encoding: Φ : B(H_A) → B(H_B) cptp, N = dim H_A, M = dim H_B → a linear CPTP map M_N(ℂ) → M_M(ℂ) (WildeQIT.EntBreaking.IsQuantumChannel) with N ≥ 2, M ≥ 1; reason: Remark 4.1's encoder needs N ≥ 2
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Main result (Fig. 1): C_cq(W) = C_X(Φ), p. 17 (Fig. 1; announced p. 2)

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
open Matrix MeasureTheory ProbabilityTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Main result (Fig. 1), arXiv:1407.8202v1, p. 17 (announced p. 2). Using the universal encoder
`E : R ∋ r ↦ |r⟩⟨r|` of Remark 4.1, the quantum channel `Φ : B(H_A) → B(H_B)` becomes the cq
channel `W : R ∋ r ↦ Φ(E(r)) =: σ_r` with a continuous bounded input alphabet, and
`C_cq(W) = C_X(Φ)`: the Holevo capacity (41) equals the capacity of `W` without input constraint,
both in its measure form (21) and in its density form (22). -/
theorem main_result_universal_encoder {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) :
    holevoCap Φ = capMeas (fun r => Φ (encE N r)) (encR N) (fun _ => 0) 0 ∧
    holevoCap Φ = capDens (fun r => Φ (encE N r)) (encR N) (fun _ => 0) 0 := by sorry

end SutterCapApprox
