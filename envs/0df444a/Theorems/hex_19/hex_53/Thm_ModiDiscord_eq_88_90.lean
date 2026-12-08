-- Prove2me | Theorems.hex_19.hex_53.Thm_ModiDiscord_eq_88_90
-- name    : ModiDiscord.eq_88_90
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:41:26.304354+00:00
-- url     : https://prove2.me/theorems/19533091-9627-52c1-81d5-8ec2d7719c47
-- title:
--   Sec. V.B.1, Eqs. (88)-(90) — discord and entanglement consumption in extended state merging for tripartite pure states
-- statement:
--   For every pure state $|\psi_{ABC}\rangle$, with $D(X|Y)$ the discord of $\rho_{XY}$ measured on $Y$ and $\Gamma(X|Y)=E_F(X:Y)+S(X|Y)$:
--   $S(A|B)=-S(A|C)$; $D(A|C)=\Gamma(A|B)$ (88); $D(A|C)-D(C|A)=\Gamma(A|B)-\Gamma(C|B)$ (89); $D(C|A)-D(C|B)=\Gamma(C|B)-\Gamma(C|A)$ (90).
--
--   Differences from the source:
--   - encoding: D(X|Y), the measurement on the party after the bar → discord of the reduced state with the measured party first (swapParties where needed); reason: discord measures the first tensor factor; same quantities
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. V.B.1, Eqs. (88)-(90), p. 30

import Definitions.hex_b3.hex_93.Def_ModiDiscord_Tripartite

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Discord and extended state merging, Eqs. (88)-(90)** (Modi et al., arXiv:1112.6238v3,
Sec. V.B.1, p. 30). For every pure state `|ψ_ABC⟩`, with `D(X|Y)` the discord of `ρ_XY` measured on
`Y` and `Γ(X|Y) = E_F(X:Y) + S(X|Y)`: `S(A|B) = −S(A|C)`; `D(A|C) = Γ(A|B)` (88);
`D(A|C) − D(C|A) = Γ(A|B) − Γ(C|B)` (89); `D(C|A) − D(C|B) = Γ(C|B) − Γ(C|A)` (90). -/
theorem eq_88_90 {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (ψ : EuclideanSpace ℂ ((A × B) × C)) (hψ : ‖ψ‖ = 1) :
    QAlgorithms.vnEntropy (rhoAB ψ) - QAlgorithms.vnEntropy (QAlgorithms.traceLeft (rhoAB ψ)) =
        -(QAlgorithms.vnEntropy (rhoAC ψ) -
          QAlgorithms.vnEntropy (QAlgorithms.traceLeft (rhoAC ψ))) ∧
    discord (swapParties (rhoAC ψ)) = gammaMerge (rhoAB ψ) ∧
    discord (swapParties (rhoAC ψ)) - discord (rhoAC ψ) =
        gammaMerge (rhoAB ψ) - gammaMerge (swapParties (rhoBC ψ)) ∧
    discord (rhoAC ψ) - discord (rhoBC ψ) =
        gammaMerge (swapParties (rhoBC ψ)) - gammaMerge (swapParties (rhoAC ψ)) := by sorry

end ModiDiscord
