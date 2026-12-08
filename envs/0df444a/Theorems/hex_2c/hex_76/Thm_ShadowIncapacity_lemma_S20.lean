-- Prove2me | Theorems.hex_2c.hex_76.Thm_ShadowIncapacity_lemma_S20
-- name    : ShadowIncapacity.lemma_S20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:29.204454+00:00
-- url     : https://prove2.me/theorems/2c768e3c-247f-524d-b154-d5b5b03d5ee6
-- title:
--   Lemma S20 — an input to M ⊗ T⁽ᵈ⁾_{q,η} with I_c ≥ qηa − q h₂(η) − (1 − q)b
-- statement:
--   Let $M=\operatorname{Tr}_EU\cdot U^\dagger:A\to B$ be a channel with isometric extension $U$ and complement $M^c=\operatorname{Tr}_BU\cdot U^\dagger$, let $\{p_x,\rho^x_A\}$ be a finite ensemble with $p_x>0$, and put $a=H(X|E)_\omega$, $b=H(X|B)_\omega$ for the cq states $\omega_{XB}=\sum_xp_x|x\rangle\langle x|\otimes M(\rho^x)$, $\omega_{XE}=\sum_xp_x|x\rangle\langle x|\otimes M^c(\rho^x)$ (S122)–(S124). For $0\le q,\eta\le1$ and $d:=\sum_x\operatorname{rank}\rho^x_A$ (S125), there is a state $\rho_{AC}$ on $H_A\otimes\mathbb C^d$ whose coherent information through $M\otimes T^{(d)}_{q,\eta}$ satisfies $I_c\ge q\eta a-q\,h_2(\eta)-(1-q)b$ (S126).
--
--   Differences from the source:
--   - encoding: N^c the complementary channel from a fixed isometric extension V of N (S1) → N := Tr_E V·V† (stinespringMap V) and N^c := Tr_B V·V† (stinespringComp V) for an arbitrary isometry V (Vᴴ V = 1) with any finite environment; reason: every channel has such a V and every full complement arises this way; the statement is made for each V, which covers the paper's fixed one
--   - encoding: S(E)_ω, I(U;E)_ω computed with the isometric extension V → S(E) computed as S(RB) of (id_R ⊗ N)(ψ_RA) for the canonical purification ψ_RA; reason: ω_RBE is pure, so S(E) = S(RB) for every V; same values
--   - encoding: 'an input to M ⊗ T⁽ᵈ⁾_{q,η}' with C ≃ ℂ^d → a density operator on A × Fin d with d = Σ_x rank ρ^x; reason: the input space of M ⊗ T⁽ᵈ⁾; same instances
--   - encoding: a finite ensemble with any zero-probability terms omitted (context of Lemma S20, p. S23) → the hypothesis ∀ x, 0 < p x for an ensemble indexed by Fin k; reason: the paper's standing convention for (S122)–(S126); same instances
-- source:
--   arXiv:2607.24693v3, Lemma S20, p. S23, PDF 32

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
import Definitions.hex_1b.hex_bf.Def_ShadowIncapacity_Activation
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Lemma S20** (Private-to-coherent-information conversion; arXiv:2607.24693v3, p. S23). Let
`M = Tr_E U · U†` be a channel `A → B` with isometric extension `U`, `M^c = Tr_B U · U†`, and let
`{p_x, ρ^x_A}` be a finite ensemble with `p_x > 0`; put `a = H(X|E)_ω`, `b = H(X|B)_ω` for the cq
states (S122)–(S123). For `0 ≤ q, η ≤ 1` and `d := Σ_x rank ρ^x_A` (S125), there is an input to
`M ⊗ T^{(d)}_{q,η}` whose coherent information satisfies `I_c ≥ qηa − q h₂(η) − (1 − q)b` (S126). -/
theorem lemma_S20 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : Uᴴ * U = 1) {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op A)
    (hens : IsEnsemble p ρ) (hp : ∀ x, 0 < p x) (q η : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ ρin : Op (A × Fin (∑ x, (ρ x).rank)), IsDensity ρin ∧
      q * η * condEntCQ p (fun x => stinespringComp U (ρ x)) - q * WildeQIT.binaryEntropy η -
          (1 - q) * condEntCQ p (fun x => stinespringMap U (ρ x)) ≤
        cohInfo ρin (tensorMap (stinespringMap U) (dephErasure (∑ x, (ρ x).rank) q η)) := by sorry

end ShadowIncapacity
