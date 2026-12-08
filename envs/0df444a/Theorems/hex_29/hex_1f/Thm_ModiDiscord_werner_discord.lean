-- Prove2me | Theorems.hex_29.hex_1f.Thm_ModiDiscord_werner_discord
-- name    : ModiDiscord.werner_discord
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:35:36.565505+00:00
-- url     : https://prove2.me/theorems/291fed31-7d24-5e1d-a1c8-9eb717fa8532
-- title:
--   Sec. II.J.1, Eqs. (46)-(47) — classical correlations and discord of the Werner state; $D=0$ only at $q=0$
-- statement:
--   Let $\rho_W=\frac{1-q}4\mathbb 1+q|\Psi^-\rangle\langle\Psi^-|$ with $-\frac13\le q\le1$, $q_\pm=\frac{1\pm q}2$ and $h(x)=-x\log_2x$. Then $\rho_W$ is a state; measuring $A$ in the standard basis gives $p_a=\frac12$ and $\rho_{B|a}=\frac{1-q}2\mathbb 1+q|1-a\rangle\langle1-a|$; and
--   $$J(B|A)=1-h(q_+)-h(q_-),\qquad D(B|A)=1+h(q_+)+h(q_-)-h(q_+/2+q/2)-3h(q_-/2),$$
--   the discord equals the projective thermal discord of Eq. (8), $\tilde D_{th}(B|A)=D(B|A)$ (since $\rho_A$ is maximally mixed), and $D(B|A)=0$ iff $q=0$.
--
--   Differences from the source:
--   - reading: ρ_W defined without a range of q (Fig. 3 plots q ∈ [0, 1]) → −1/3 ≤ q ≤ 1; reason: exactly the q for which ρ_W is a density matrix; the formulas hold on that whole range
--   - reading: ρ_{B|a} = (1 − q)/4 · 1 + (q/2)|1 − a⟩⟨1 − a| with p_a = 1/2 → the normalised conditional state condStateB = (1 − q)/2 · 1 + q |1 − a⟩⟨1 − a|; reason: the printed operator has trace 1/2: it is p_a ρ_{B|a}
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.J.1, Eqs. (46)-(47), p. 15

import Definitions.hex_0f.hex_3f.Def_ModiDiscord_Examples

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Discord of the Werner state, Eqs. (46)-(47)** (Modi et al., arXiv:1112.6238v3, Sec. II.J.1,
p. 15). Let `ρ_W = (1 − q)/4 · 𝟙 + q |Ψ⁻⟩⟨Ψ⁻|` with `q ∈ [−1/3, 1]` (exactly the `q` for which
`ρ_W` is a state), `q_± = (1 ± q)/2`, `h(x) = −x log₂ x`. Measuring `A` in the standard basis gives
`p_a = 1/2` and normalised conditional states `ρ_{B|a} = (1 − q)/2 · 𝟙 + q |1 − a⟩⟨1 − a|`;
`J(B|A) = 1 − h(q₊) − h(q₋)`, `D(B|A) = 1 + h(q₊) + h(q₋) − h(q₊/2 + q/2) − 3 h(q₋/2)`, and
`D(B|A) = 0` iff `q = 0`. Since `ρ_A` is maximally mixed, discord and the (projective) thermal
discord of Eq. (8) coincide, `D̃_th(B|A) = D(B|A)`. -/
theorem werner_discord (q : ℝ) (hq₀ : -1 / 3 ≤ q) (hq₁ : q ≤ 1) :
    QAlgorithms.IsDensityMatrix (wernerState q) ∧
    (∀ a : Fin 2, probA (wernerState q) (Matrix.single a a 1) = 1 / 2 ∧
      condStateB (wernerState q) (Matrix.single a a 1) =
        (((1 - q) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (q : ℂ) • Matrix.single (1 - a) (1 - a) 1) ∧
    classicalCorr (wernerState q) = 1 - hlog ((1 + q) / 2) - hlog ((1 - q) / 2) ∧
    discord (wernerState q) = 1 + hlog ((1 + q) / 2) + hlog ((1 - q) / 2) -
      hlog ((1 + q) / 2 / 2 + q / 2) - 3 * hlog ((1 - q) / 2 / 2) ∧
    thermalDiscord (wernerState q) = discord (wernerState q) ∧
    (discord (wernerState q) = 0 ↔ q = 0) := by sorry

end ModiDiscord
