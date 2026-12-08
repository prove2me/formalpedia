-- Prove2me | Theorems.hex_27.hex_7c.Thm_QReadingCap_proposition_4
-- name    : QReadingCap.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:45.227536+00:00
-- url     : https://prove2.me/theorems/277c0762-1c5e-54bd-95eb-099591d4b4ae
-- title:
--   Proposition 4 — $p_{\mathrm{succ}}\le2^{-n\sup_{\alpha>1}(1-1/\alpha)(R-\tilde I_\alpha(\mathcal E_X))}$
-- statement:
--   Let $\{N^x\}$ be environment-parametrized with environment states $\{\theta^x_E\}$ (finite dimensions). For every reading protocol with $n\ge1$ calls and $|\mathcal M|=m\ge1$ messages, rate $R=\frac1n\log_2m$ and success probability $p_{\mathrm{succ}}$, and every $\alpha>1$,
--   $$p_{\mathrm{succ}}\le2^{-n(1-\frac1\alpha)(R-\tilde I_\alpha(\mathcal E_X))},\qquad\tilde I_\alpha(\mathcal E_X)=\max_{p_X}\tilde I_\alpha(X;E)_\theta,$$
--   stated as: for every real $r\ge\tilde I_\alpha(\mathcal E_X)$, $p_{\mathrm{succ}}\le2^{-n(1-1/\alpha)(R-r)}$.
--
--   Differences from the source:
--   - reading: Hilbert spaces H_B′, H_B, H_E and reader systems of arbitrary dimension (Section II-A) → finite-dimensional B′, B, E (finite index types); reader registers of every finite dimension; reason: the proofs rest on finite-dimensional tools ([57], [41], [53] 'in finite dimensions', [31]); Definition 1's one-design I/d and the maximally entangled Φ exist only in finite dimension (BRIEF standing assumption on dimension)
--   - encoding: quantum channels N^x_{B′→B} (CPTP maps) forming the memory cell → N : χ → WildeQIT.QChannel β' β (published Kraus form), cell x ↦ (N x).apply; reason: every finite-dimensional channel has a Kraus form; same instances
--   - encoding: reader memory systems R_1, …, R_n of arbitrary dimensions and adaptive channels A^i_{R_iB_i→R_{i+1}B′_{i+1}} → one register Fin d in every round (d arbitrary); adaptive channels are ℕ-indexed Kraus families; A k is used after call k+1; reason: a smaller register embeds isometrically in a common larger one and a finite Kraus family pads with zero operators, so exactly the same success probabilities arise
--   - encoding: alphabet X = {1, …, |X|}, |X| a positive integer → a nonempty finite type χ; reason: relabelling; same instances
--   - encoding: p_succ ≤ 2^{−n sup_{α>1}(1−1/α)(R−Ĩ_α(E_X))} → ∀ α > 1, ∀ r : ℝ with Ĩ_α(E_X) ≤ r, p_succ ≤ 2^{−n(1−1/α)(R−r)}; reason: 2^{−n·sup} = inf over α; the bound for all r ≥ Ĩ_α is equivalent to the bound at Ĩ_α by continuity, also when Ĩ_α = ±∞
--   - encoding: any (n, R, ε) protocol → any valid protocol (no ε hypothesis); reason: ε enters only through p_succ ≥ 1 − ε; a protocol with p_succ > 0 is an (n, R, ε) protocol for some ε ∈ (0,1) and p_succ = 0 satisfies the bound trivially; equivalent
--   - encoding: max_{p_X} → ⨆ over probability vectors p : χ → ℝ (IsProb p), in EReal; reason: a continuous function on the compact simplex attains its supremum; same value
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Proposition 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators
import Definitions.hex_0f.hex_56.Def_QReadingCap_Divergences
import Definitions.hex_67.hex_58.Def_QReadingCap_Protocols
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_2b.hex_9f.Def_QReadingCap_CellClasses
import Definitions.hex_a7.hex_be.Def_QReadingCap_Examples
import Definitions.hex_07.hex_20.Def_QReadingCap_Bosonic

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3.

Proposition 4 (p. 8, (V.26)–(V.27)): "The success probability p_succ of any (n, R, ε) quantum
reading protocol for an environment-parametrized memory cell E_X with associated environment states
{θ^x_E}_{x∈X} is bounded from above as p_succ ≤ 2^{−n sup_{α>1}(1−1/α)(R−Ĩ_α(E_X))}, where
Ĩ_α(E_X) = max_{p_X} Ĩ_α(X; E)_θ, for θ_XE as defined in (V.24)."
-/

open scoped Matrix ComplexOrder Kronecker

namespace QReadingCap

theorem proposition_4 {χ β' β γ : Type} [Fintype χ] [DecidableEq χ] [Nonempty χ] [Fintype β'] [DecidableEq β']
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (N : χ → WildeQIT.QChannel β' β) (θ : χ → Matrix γ γ ℂ)
    (hN : IsEnvParam (cellOfQChannels N) θ) (n d m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : Strategy (Fin d) β' β (Fin m)) (hS : S.IsValid) (enc : Fin m → Fin n → χ)
    (α : ℝ) (hα : 1 < α) (r : ℝ)
    (hr : (⨆ (p : χ → ℝ) (_ : IsProb p), renyiMI α (cqState p θ)) ≤ (r : EReal)) :
    succProb S (cellOfQChannels N) enc ≤
      (2 : ℝ) ^ (-(n : ℝ) * (1 - 1 / α) * (Real.logb 2 m / n - r)) := by sorry

end QReadingCap
