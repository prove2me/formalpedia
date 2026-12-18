-- Prove2me | Theorems.hex_42.hex_e0.Thm_ShadowIncapacity_proposition_S22
-- name    : ShadowIncapacity.proposition_S22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:32.959899+00:00
-- url     : https://prove2.me/theorems/42e084b2-9fef-5530-aa9f-09e220f5eebb
-- title:
--   Proposition S22 — Ω_H ⪰ 0, Ω_H^{Γ_BB'} ⪰ 0, Tr_BB' Ω_H = 1/4; M_H is a trace-preserving PPT channel
-- statement:
--   The state $\Omega_H$ of (S146), regrouped as $AA':BB'$, satisfies $\Omega_H\succeq0$, $\Omega_H^{\Gamma_{BB'}}\succeq0$ and $\operatorname{Tr}_{BB'}\Omega_H=\frac14 1_{AA'}$ (S147). Consequently $J_H=4\Omega_H$ is the unnormalized Choi matrix of the channel $M_H:AA'\to BB'$ of (S153), which is a trace-preserving PPT channel.
--
--   Differences from the source:
--   - encoding: 'J_H = 4Ω_H is the unnormalized Choi matrix of a trace-preserving PPT channel M_H' → choiMatrix M_H = 4 Ω_H and IsPPTChannel M_H (complex-linear, CP, TP, Choi matrix with positive partial transpose on BB'), for M_H defined by (S153); reason: the channel is the one the paper defines by (S153); same content
-- source:
--   arXiv:2607.24693v3, Proposition S22, p. S26, PDF 35

import Mathlib
import Definitions.hex_82.hex_32.Def_ShadowIncapacity_PPTPartner

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S22** (PPT and trace-preserving Choi conditions; arXiv:2607.24693v3, p. S26). The
state `Ω_H` satisfies `Ω_H ⪰ 0`, `Ω_H^{Γ_{BB'}} ⪰ 0`, `Tr_{BB'} Ω_H = (1/4) 1_{AA'}` (S147) (bipartition
`AA' : BB'`). Consequently `J_H = 4Ω_H` is the unnormalized Choi matrix of the trace-preserving PPT
channel `M_H : AA' → BB'` of Eq. (S153). -/
theorem proposition_S22 :
    OmegaH.PosSemidef ∧ (ptB OmegaH).PosSemidef ∧
    WildeQIT.partialTraceRight OmegaH = (1 / 4 : ℂ) • (1 : Op (Fin 2 × Fin 2)) ∧
    choiMatrix MH = (4 : ℂ) • OmegaH ∧ IsPPTChannel MH := by sorry

end ShadowIncapacity
