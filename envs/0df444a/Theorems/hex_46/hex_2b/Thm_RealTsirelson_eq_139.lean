-- Prove2me | Theorems.hex_46.hex_2b.Thm_RealTsirelson_eq_139
-- name    : RealTsirelson.eq_139
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:54.328226+00:00
-- url     : https://prove2.me/theorems/462b2f87-aa13-5cb8-b4e6-60d10e4b94ac
-- title:
--   Equations (139a)–(139b) — $\mathrm{QT}\cong\mathrm{RQT}^{\rm inv}_{C_4}$ and $\mathrm{QT}^{\rm inv}_G\cong\mathrm{RQT}^{\rm inv}_{C_4\times G}$ (corrected: channel part)
-- statement:
--   **Equations (139a)–(139b) (Section 4.1.4).** Let $U_A$, $U_B$ be unitary representations of a group $G$.
--
--   1. $(k,g)\mapsto J_d^k\,\Gamma(U(g))$ is an orthogonal representation of $C_4\times G$.
--   2. $S^{G,J}_{\mathbb R}$ and $E^{G,J}_{\mathbb R}$ are exactly the RQT states and effects invariant under this action; hence $\tfrac12\Gamma$ and $\Gamma$ are bijections from the $G$-invariant QT states and effects onto the states and effects of the $C_4\times G$-superselected RQT: $\mathrm{QT}^{\rm inv}_G\cong\mathrm{RQT}^{\rm inv}_{C_4\times G}$ (139b).
--   3. Channels (corrected): every $G$-equivariant QT channel is realified by a $C_4\times G$-equivariant real CPTP map, and every $J$-linear $C_4\times G$-equivariant real CPTP map realifies exactly one $G$-equivariant QT channel.
--   4. For the trivial symmetry, $\mathrm{QT}\cong\mathrm{RQT}^{\rm inv}_{C_4}$ (139a): $\tfrac12\Gamma$ and $\Gamma$ are bijections from all QT states and effects onto the $C_4$-invariant ($J_d$-conjugation invariant) RQT states and effects; every QT channel is realified by a $C_4$-equivariant real channel, and every $J$-linear $C_4$-equivariant real channel realifies exactly one QT channel.
--
--   Differences from the source:
--   - correction: "The reasoning extends directly to effects and channels": QT channels correspond to the channels of $\mathrm{RQT}^{\rm inv}_{C_4\times G}$ → (c1) existence of an equivariant real realification and (c2) uniqueness of the QT channel behind every $J$-linear equivariant real channel, for $C_4\times G$ and for $C_4$; reason: as printed the channel correspondence is false: equivariance under $C_4$ is equivariance under the conjugation channel $X\mapsto J_dXJ_d^T$, as in (126b)/(133) (page image p. 27), and $\mathrm{Ad}_\Gamma(\Phi)=\Gamma\circ\Phi\circ\Gamma^{-1}$ is defined only on $\Gamma(M_{d_A}(\mathbb C))$. Counterexample: $d_A=d_B=1$, $G$ trivial; the only CPTP map on $M_1(\mathbb C)$ is the identity, but $X\mapsto ZXZ$, $Z=\operatorname{diag}(1,-1)$, is real CPTP and satisfies $J(ZJ^TXJZ)J^T=ZXZ$ ($ZJ=-JZ$), so it lies in $C^{G,J}_{\mathbb R}(1\to1)$; on $\Gamma(c)$ it gives $\Gamma(\bar c)$ (complex conjugation, not a complex-linear map), and the twirl $X\mapsto\frac12(X+JXJ^T)$ is a third member that agrees with the identity on $\Gamma(M_1(\mathbb C))$. The corrected clause is what the proof's construction and the $J$-linearity used after Eq. (181) (p. 40) support; it excludes only the $J$-antilinear members of $C^{G,J}_{\mathbb R}$; the same map is $C_4\times G$-equivariant for trivial $G$
--   - generalization: $G$ compact (Section 4.1.4, p. 30, assumed so that an orthogonal representation exists) → $G$ an arbitrary group with a unitary representation; reason: the orthogonal representation $(k,g)\mapsto J_d^k\Gamma(U(g))$ exists for every group; a compact group is a group
--   - reading: "$\cong$" in (139a), (139b) → explicit bijections $\tfrac12\Gamma$ on states, $\Gamma$ on effects, and the (corrected) channel correspondence; reason: Section 4.1.4 derives (139) from Theorem 17, whose isomorphism is $(\tfrac12\Gamma,\Gamma,\mathrm{Ad}_\Gamma)$
--   - encoding: the group $C_4=\langle a\mid a^4=e\rangle$ → `Multiplicative (ZMod 4)`, acting by $k\mapsto J_d^{k}$; reason: the same cyclic group of order 4
-- source:
--   arXiv:2610.06767v1, Equations (139a)-(139b) (Section 4.1.4), p. 30

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Equations (139a)–(139b)** (Section 4.1.4, arXiv:2610.06767v1, p. 30; channel part corrected).
Let `U_A`, `U_B` be unitary representations of a group `G`.
(a) `(k, g) ↦ J_d^k Γ(U(g))` is an orthogonal representation of `C₄ × G`;
(b) `S^{G,J}_ℝ` and `E^{G,J}_ℝ` are exactly the states and effects of RQT invariant under it, so
`½Γ` and `Γ` are bijections from the `G`-invariant QT states and effects onto the states and
effects of the `C₄ × G`-superselected RQT (`QT^inv_G ≅ RQT^inv_{C₄×G}`, (139b));
(c) channels: every `G`-equivariant QT channel is realified by a `C₄ × G`-equivariant real
channel, and every `J`-linear `C₄ × G`-equivariant real channel realifies exactly one
`G`-equivariant QT channel;
(d) for the trivial symmetry (`QT ≅ RQT^inv_{C₄}`, (139a)): `½Γ` and `Γ` are bijections from all
QT states and effects onto the `C₄`-invariant RQT states and effects, every QT channel is
realified by a `C₄`-equivariant real channel, and every `J`-linear `C₄`-equivariant real channel
realifies exactly one QT channel. -/
theorem eq_139 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) :
    (∃ O : Multiplicative (ZMod 4) × G →* Matrix.orthogonalGroup (Fin 2 × ι) ℝ,
        ∀ h, (O h : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) = c4G UA h) ∧
      SR UA = StRinv (c4G UA) ∧ ER UA = EffRinv (c4G UA) ∧
      Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StInv UA) (StRinv (c4G UA)) ∧
      Set.BijOn RealQT.stdMap (EffInv UA) (EffRinv (c4G UA)) ∧
      (∀ Φ ∈ ChanInv UA UB, ∃ Φt ∈ ChanRinv (c4G UA) (c4G UB), Realifies Φt Φ) ∧
      (∀ Φt ∈ ChanRinv (c4G UA) (c4G UB), IsJLinear Φt →
        ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, Φ ∈ ChanInv UA UB ∧ Realifies Φt Φ) ∧
      Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ)
        {ρ : Matrix ι ι ℂ | RealQT.IsDensity ρ} (StRinv (c4 ι)) ∧
      Set.BijOn RealQT.stdMap {E : Matrix ι ι ℂ | RealQT.IsEffect E} (EffRinv (c4 ι)) ∧
      (∀ Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, RealQT.IsCPTP Φ →
        ∃ Φt ∈ ChanRinv (c4 ι) (c4 κ), Realifies Φt Φ) ∧
      ∀ Φt ∈ ChanRinv (c4 ι) (c4 κ), IsJLinear Φt →
        ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, RealQT.IsCPTP Φ ∧ Realifies Φt Φ := by sorry

end RealTsirelson
