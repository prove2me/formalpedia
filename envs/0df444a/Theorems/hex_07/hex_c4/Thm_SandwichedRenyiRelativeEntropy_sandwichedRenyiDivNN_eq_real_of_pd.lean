-- Prove2me | Theorems.hex_07.hex_c4.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_eq_real_of_pd
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_eq_real_of_pd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:41:08.89715+00:00
-- url     : https://prove2.me/theorems/07c4a2fb-a2ee-5115-b29c-c1575180bb0e
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div NN eq real of pd
-- statement:
--   The NN divergence agrees with the real analytic definition on PD pairs.
--   Source: arXiv:2607.05492v1, main.tex:1664–1683; relates
--   `sandwichedRenyiDivNN_monotone` to `sandwichedRenyiDiv_monotone`.
--   This identity applies separately to the input and output pairs when all
--   four operators are positive definite. The only parameter needed here is `0 < α`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Theorem1.lean#L42-L53
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Theorem1.lean#L42-L53

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_eq_real_of_pd
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα : 0 < α) {ρ σ : L ℋ}
    (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    sandwichedRenyiDivNN α ρ σ = (sandwichedRenyiDiv α ρ σ : EReal) := by sorry
