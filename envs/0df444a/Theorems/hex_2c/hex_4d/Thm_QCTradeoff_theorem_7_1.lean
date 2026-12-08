-- Prove2me | Theorems.hex_2c.hex_4d.Thm_QCTradeoff_theorem_7_1
-- name    : QCTradeoff.theorem_7_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:41.688497+00:00
-- url     : https://prove2.me/theorems/2c4de4aa-3ef1-5eaa-823a-05bb6bd4cfeb
-- title:
--   Theorem 7.1 — information versus disturbance: $S(E)\ge X_\epsilon(E,R)$ and $\chi(F^{BC})\ge nX_\epsilon(E,R)$
-- statement:
--   Let $E$ be a valid ensemble, $n\ge1$, $R\ge0$, and let $\Gamma$ be a CPTP map from $B=(\mathbb C^d)^{\otimes n}$ to $B\otimes C$, $C$ a finite classical register, whose output on every block state $\phi_I$ is classical on $C$, $\Gamma(\phi_I)=\sum_j\tilde\phi_{I,j}^B\otimes p(j|I)|j\rangle\langle j|^C$. Suppose
--   1. $H(I:j)\ge nR$, where $j$ is the classical output on $C$ (with $p(j|I)=\mathrm{Tr}[(1\otimes|j\rangle\langle j|)\Gamma(\phi_I)]$);
--   2. the mean letterwise fidelity $\bar F(E^{\otimes n},\mathrm{Tr}_C\circ\Gamma(E^{\otimes n}))=\sum_Ip_I\frac1n\sum_kF(\phi_{i_k},\mathrm{Tr}_{\neq k}\mathrm{Tr}_C\Gamma(\phi_I))\ge1-\epsilon$.
--
--   Then, for $\epsilon>0$, $S(E)\ge X_\epsilon(E,R)$, and the Holevo quantity of $F^{BC}=\{\Gamma(\phi_I),p_I\}$ satisfies $\chi(F^{BC})\ge nX_\epsilon(E,R)$.
--
--   Differences from the source:
--   - reading: X̄_ε(E, R) = R + M̄_ε(E, R) with the mean letterwise fidelity (p. 31) → X_ε(E, R) = R + M_ε(E, R), the single-copy function with the block fidelity; reason: "Since F and F̄ are identical for a single copy, we have M̄_ε(E, R) = M_ε(E, R)" (p. 31)
--   - encoding: "C is classical" → the output Γ(ϕ_I) is block diagonal on C for every signal I (Eq. (113)); reason: Eq. (113) is the form of the output on the signals
--   - encoding: R a classical rate → hypothesis 0 ≤ R; reason: rates are nonnegative throughout the paper; for R < 0 the defining sets are empty
--   - encoding: block length n → hypothesis 1 ≤ n; reason: the mean letterwise fidelity is defined for n ≥ 1
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 7.1, p. 31

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode
import Definitions.hex_a1.hex_6d.Def_QCTradeoff_Blind

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Theorem 7.1** (arXiv:quant-ph/0204038v1, p. 31). Let `E` be a valid ensemble, `n ≥ 1`, and `Γ` a CPTP
map from `B = (ℂ^H)^{⊗n}` to `B ⊗ C` whose output on every block state `ϕ_I` is classical on `C`.
If `H(I : j) ≥ nR` for the classical output `j` and the mean letterwise fidelity of `Tr_C ∘ Γ` on
`E^{⊗n}` is at least `1 − ε`, then, for `ε > 0`, `S(E) ≥ X_ε(E, R)` and the Holevo quantity of
`F^{BC} = {Γ(ϕ_I), p_I}` satisfies `χ(F^{BC}) ≥ n X_ε(E, R)`. -/
theorem theorem_7_1 {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (hE : E.IsValid) (n : ℕ) (hn : 1 ≤ n) (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) (dC : ℕ)
    (Γ : WildeQIT.QChannel (Fin n → H) ((Fin n → H) × Fin dC))
    (hcl : ∀ I : Fin n → ι, IsClassicalOn (Γ.apply (proj (blockVec E.ψ I))))
    (hinfo : (n : ℝ) * R ≤
      mutualInfo (fun (I : Fin n → ι) (j : Fin dC) =>
        blockProb E.p I * cProb (Γ.apply (proj (blockVec E.ψ I))) j))
    (hfid : 1 - ε ≤
      ∑ I : Fin n → ι, blockProb E.p I * letterFid E.ψ I (traceC (Γ.apply (proj (blockVec E.ψ I))))) :
    Xeps E ε R ≤ E.entropy ∧
    (n : ℝ) * Xeps E ε R ≤ holevo (fun I : Fin n → ι => Γ.apply (proj (blockVec E.ψ I)))
      (blockProb E.p) := by sorry

end QCTradeoff
