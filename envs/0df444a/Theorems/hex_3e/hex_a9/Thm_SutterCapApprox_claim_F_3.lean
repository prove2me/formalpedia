-- Prove2me | Theorems.hex_3e.hex_a9.Thm_SutterCapApprox_claim_F_3
-- name    : SutterCapApprox.claim_F_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:10.282502+00:00
-- url     : https://prove2.me/theorems/3ea961fc-bf88-5b60-8a8a-a509b6da7718
-- title:
--   Claim F.3: $|H(\rho_1)-H(\rho_2)|\le\sqrt m\log(\frac1{ce}\vee e)\|\rho_1-\rho_2\|_{tr}$
-- statement:
--   Let $\rho_1,\rho_2$ be density matrices on $\mathbb C^m$, $m\ge1$, with $c:=\min_{i\in\{1,2\}}\min\operatorname{spec}\rho_i>0$. Then $|H(\rho_1)-H(\rho_2)|\le L_m\|\rho_1-\rho_2\|_{tr}$ with $L_m:=\sqrt m\log(\frac1{ce}\vee e)$ (entropy and logarithm base 2).
--
--   Differences from the source:
--   - encoding: m = dim H → hypothesis 1 ≤ m; reason: H carries density operators
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Claim F.3 (proof of Lemma 4.6), p. 30

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Claim F.3 (proof of Lemma 4.6), arXiv:1407.8202v1, p. 30. Let `ρ₁, ρ₂ ∈ D(H)` with
`m = dim H` and `c := min_{i ∈ {1,2}} min spec ρᵢ > 0`. Then
`|H(ρ₁) − H(ρ₂)| ≤ L_m ‖ρ₁ − ρ₂‖_tr` with `L_m := √m log(1/(ce) ∨ e)`. -/
theorem claim_F_3 {m : ℕ} (hm : 1 ≤ m) (ρ1 ρ2 : Matrix (Fin m) (Fin m) ℂ)
    (h1 : SuperaddPerm.IsDensity ρ1) (h2 : SuperaddPerm.IsDensity ρ2)
    (hc : 0 < min (minEig ρ1) (minEig ρ2)) :
    |vnEntropy ρ1 - vnEntropy ρ2| ≤
      Real.sqrt m * Real.logb 2 (max (1 / (min (minEig ρ1) (minEig ρ2) * Real.exp 1)) (Real.exp 1))
        * SuperaddPerm.traceNorm (ρ1 - ρ2) := by sorry

end SutterCapApprox
