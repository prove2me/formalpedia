-- Prove2me | Theorems.hex_12.hex_d5.Thm_RealTsirelson_theorem_17
-- name    : RealTsirelson.theorem_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:09.004115+00:00
-- url     : https://prove2.me/theorems/12d54a4f-dca2-5ed6-81dc-986db7f5fbd6
-- title:
--   Theorem 17 — the $G$-invariant QT embeds in RQT via $(\tfrac12\Gamma,\Gamma,\mathrm{Ad}_\Gamma)$ preserving Born pairings (corrected: channel clause; $\mathrm{Eff}(B)\to\mathrm{Eff}(A)$)
-- statement:
--   **Theorem 17 (the embedded real quantum theory of the symmetry).** Let $U_A$, $U_B$ be unitary representations of a group $G$ on $\mathbb C^{d_A}$, $\mathbb C^{d_B}$, and let $S^{G,J}_{\mathbb R}(A)$, $E^{G,J}_{\mathbb R}(A)$, $C^{G,J}_{\mathbb R}(A\to B)$ be the sets (131)–(133). Then:
--
--   1. $\rho\mapsto\tfrac12\Gamma(\rho)$ is a bijection from the invariant states $\mathrm{St}_{\mathrm{QT}^{\rm inv}_G}(A)$ onto $S^{G,J}_{\mathbb R}(A)$ (134a);
--   2. $F\mapsto\Gamma(F)$ is a bijection from the invariant effects $\mathrm{Eff}_{\mathrm{QT}^{\rm inv}_G}(A)$ onto $E^{G,J}_{\mathbb R}(A)$ (134b);
--   3. (channels, corrected) every equivariant channel $\Phi\in\mathrm{Chan}_{\mathrm{QT}^{\rm inv}_G}(A\to B)$ has a realification $\tilde\Phi\in C^{G,J}_{\mathbb R}(A\to B)$, i.e. $\tilde\Phi(\Gamma(X))=\Gamma(\Phi(X))$ for all $X$; and every $\tilde\Phi\in C^{G,J}_{\mathbb R}(A\to B)$ that is $J$-linear ($\tilde\Phi(J_{d_A}Y)=J_{d_B}\tilde\Phi(Y)$ whenever $[Y,J_{d_A}]=0$) realifies exactly one $\Phi\in\mathrm{Chan}_{\mathrm{QT}^{\rm inv}_G}(A\to B)$;
--   4. Born pairings are preserved: $\operatorname{Tr}[\rho F]=\operatorname{Tr}[\tfrac12\Gamma(\rho)\Gamma(F)]$, and $\operatorname{Tr}[E\,\Phi(\rho)]=\operatorname{Tr}[\Gamma(E)\,\tilde\Phi(\tfrac12\Gamma(\rho))]$ (135) for invariant $\rho$ on $A$, invariant $E$ on $B$, equivariant $\Phi$ and any $\tilde\Phi\in C^{G,J}_{\mathbb R}(A\to B)$ realifying $\Phi$.
--
--   Differences from the source:
--   - correction: $\Phi\mapsto\mathrm{Ad}_\Gamma(\Phi)=\Gamma\circ\Phi\circ\Gamma^{-1}$ identifies $\mathrm{Chan}_{\mathrm{QT}^{\rm inv}_G}(A\to B)$ with $C^{G,J}_{\mathbb R}(A\to B)$ (Eqs. (133), (134c)) → (c1) every equivariant $\Phi$ has a realification $\tilde\Phi\in C^{G,J}_{\mathbb R}$ with $\tilde\Phi\circ\Gamma=\Gamma\circ\Phi$; (c2) every $J$-linear $\tilde\Phi\in C^{G,J}_{\mathbb R}$ realifies exactly one equivariant $\Phi$; reason: as printed the channel correspondence is false: $\mathcal J$ in (126b)/(133) is the conjugation channel (page image p. 27), and $\mathrm{Ad}_\Gamma(\Phi)=\Gamma\circ\Phi\circ\Gamma^{-1}$ is defined only on $\Gamma(M_{d_A}(\mathbb C))$. Counterexample: $d_A=d_B=1$, $G$ trivial; the only CPTP map on $M_1(\mathbb C)$ is the identity, but $X\mapsto ZXZ$, $Z=\operatorname{diag}(1,-1)$, is real CPTP and satisfies $J(ZJ^TXJZ)J^T=ZXZ$ ($ZJ=-JZ$), so it lies in $C^{G,J}_{\mathbb R}(1\to1)$; on $\Gamma(c)$ it gives $\Gamma(\bar c)$ (complex conjugation, not a complex-linear map), and the twirl $X\mapsto\frac12(X+JXJ^T)$ is a third member that agrees with the identity on $\Gamma(M_1(\mathbb C))$. The corrected clause is what the proof's construction and the $J$-linearity used after Eq. (181) (p. 40) support; it excludes only the $J$-antilinear members of $C^{G,J}_{\mathbb R}$
--   - correction: the triple is isomorphic to $(\mathrm{St}(A),\mathrm{Eff}_{\mathrm{QT}^{\rm inv}_G}(B),\mathrm{Chan}(A\to B))$ → the effect bijection is from $\mathrm{Eff}_{\mathrm{QT}^{\rm inv}_G}(A)$; reason: typo: the map (134) on the same page has domain $\mathrm{Eff}_{\mathrm{QT}^{\rm inv}_G}(A)$ and $E^{G,J}_{\mathbb R}(A)$ is a set on $A$
--   - correction: $\operatorname{Tr}[\Gamma(E)\mathrm{Ad}_\Gamma(\phi)\circ\frac12\Gamma(\rho)]$ in (135) → $\operatorname{Tr}[\Gamma(E)\tilde\Phi(\frac12\Gamma(\rho))]$ for every $\tilde\Phi\in C^{G,J}_{\mathbb R}$ realifying $\Phi$; reason: typo $\phi\to\Phi$; $\mathrm{Ad}_\Gamma(\Phi)$ is defined only on the image of $\Gamma$, where every realification agrees with it
--   - generalization: $G$ a Lie or finite group (p. 24) → $G$ an arbitrary group with a unitary representation; reason: the statement uses only the group law and the representation; a Lie or finite group is a group
--   - encoding: Born rule $\operatorname{Tr}[E\Phi(\rho)]$, CPTP maps → $\operatorname{Re}\operatorname{Tr}$; complete positivity in Kraus form over $\mathbb C$ and $\mathbb R$; reason: the complex trace is real for Hermitian arguments; Kraus form is equivalent to complete positivity over either field
-- source:
--   arXiv:2610.06767v1, Theorem 17, p. 28

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Theorem 17** (the embedded real quantum theory of the symmetry, arXiv:2610.06767v1, pp. 28–29;
channel clause corrected). Let `U_A`, `U_B` be unitary representations of a group `G`.
(a) `ρ ↦ ½Γ(ρ)` is a bijection from `St_{QT^inv_G}(A)` onto `S^{G,J}_ℝ(A)` (Eqs. (131), (134a));
(b) `F ↦ Γ(F)` is a bijection from `Eff_{QT^inv_G}(A)` onto `E^{G,J}_ℝ(A)` (Eqs. (132), (134b));
(c1) every `Φ ∈ Chan_{QT^inv_G}(A → B)` has a realification `Φ̃ ∈ C^{G,J}_ℝ(A → B)`,
`Φ̃ ∘ Γ = Γ ∘ Φ` (Eqs. (133), (134c));
(c2) every `J`-linear `Φ̃ ∈ C^{G,J}_ℝ(A → B)` realifies exactly one `Φ ∈ Chan_{QT^inv_G}(A → B)`;
(d) Born pairings are preserved: `Re Tr[ρ F] = Tr[½Γ(ρ) Γ(F)]` and
`Re Tr[E Φ(ρ)] = Tr[Γ(E) Φ̃(½Γ(ρ))]` whenever `Φ̃` realifies `Φ` (Eq. (135)). -/
theorem theorem_17 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) :
    Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StInv UA) (SR UA) ∧
      Set.BijOn RealQT.stdMap (EffInv UA) (ER UA) ∧
      (∀ Φ ∈ ChanInv UA UB, ∃ Φt ∈ CR UA UB, Realifies Φt Φ) ∧
      (∀ Φt ∈ CR UA UB, IsJLinear Φt →
        ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, Φ ∈ ChanInv UA UB ∧ Realifies Φt Φ) ∧
      (∀ ρ ∈ StInv UA, ∀ F ∈ EffInv UA,
        (ρ * F).trace.re = ((1 / 2 : ℝ) • RealQT.stdMap ρ * RealQT.stdMap F).trace) ∧
      ∀ ρ ∈ StInv UA, ∀ E ∈ EffInv UB, ∀ Φ ∈ ChanInv UA UB, ∀ Φt ∈ CR UA UB,
        Realifies Φt Φ →
          (E * Φ ρ).trace.re = (RealQT.stdMap E * Φt ((1 / 2 : ℝ) • RealQT.stdMap ρ)).trace := by sorry

end RealTsirelson
