-- Prove2me | Theorems.hex_15.hex_24.Thm_ProperEqExtensive_lemma_5_4
-- name    : ProperEqExtensive.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:11.638628+00:00
-- url     : https://prove2.me/theorems/152452e0-a92a-5532-866c-ac60e1aac720
-- title:
--   Lemma 5.4 — a polynomial-time fixed-point circuit for ε-sequentially proper equilibria, piecewise linear for polymatrix games
-- statement:
--   There is a polynomial-time algorithm that maps every extensive-form game $\Gamma$ (total sequence-form dimension $d$) to an arithmetic circuit $F:[0,1]\times Q\to Q$, $Q=[0,1]^d\times[0,1]^t$, with gates $+,-,\times,\max,\min$ and rational constants, such that for every $\varepsilon\in(0,1]$ every fixed point $F(\varepsilon,x,\alpha)=(x,\alpha)$ has $x$ an $\varepsilon$-sequentially proper equilibrium (LP (4) convention), every limit point of fixed points $x(\varepsilon)$ as $\varepsilon\to0^+$ is a normal-form proper equilibrium of $\Gamma$, and if $\Gamma$ is polymatrix then $F$ is piecewise linear when $\varepsilon$ is treated as a constant.
--
--   Differences from the source:
--   - encoding: a poly(size(Γ))-time algorithm constructing F → a CookPvsNP.PolyTimeComputable map from the code of Γ to the code of F; inputs ordered ε, x (players in order), α; reason: explicit machine model and circuit layout
--   - reading: for each ε > 0 → for each ε ∈ (0,1]; reason: F's first argument ranges over [0,1]
--   - reading: "x(ε) is an ε-sequentially proper equilibrium" → LP (4) version (coordinates ≥ (ε/2)^{d_i}); reason: the paper's convention after Lemma 4.1; the proof solves (4)
--   - reading: "every limit point of {x(ε)}ε→0+" → every cluster point along 𝓝[>] 0 of any selection ε ↦ (x(ε), α(ε)) of fixed points; reason: the paper fixes no selection
--   - reading: "piecewise linear if ε is treated as a constant" → every multiplication gate has an operand that is a constant gate or depends on no input other than ε; reason: ε then acts as a constant
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 5.4, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 5.4, p. 14 (PDF 16): a polynomial-time algorithm maps every
extensive-form game `Γ` (total sequence-form dimension `d = ∑_i d_i`) to an arithmetic circuit
`F : [0,1] × Q → Q`, `Q = [0,1]^d × [0,1]^t` (gates `+, −, ×, max, min`, rational constants;
input `0` is `ε`, then `x`, then `α`), such that for every `ε ∈ (0,1]` every fixed point
`F(ε, x, α) = (x, α)` has `x` an `ε`-sequentially proper equilibrium (LP (4) convention), every limit
point of fixed points `x(ε)` as `ε → 0⁺` is a normal-form proper equilibrium of `Γ`, and for
polymatrix `Γ` the circuit is piecewise linear when `ε` is treated as a constant. -/
theorem lemma_5_4 :
    ∃ A : List Bool → List Bool, CookPvsNP.PolyTimeComputable A ∧
      ∀ Γ : EFG, ∃ (F : Circuit) (t : ℕ), A Γ.enc = encCircuit F ∧
        F.HasShape (1 + Γ.dim + t) (Γ.dim + t) ∧
        F.MapsCube (1 + Γ.dim + t) (Γ.dim + t) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + Γ.dim + t → v k ∈ Set.Icc (0 : ℝ) 1) →
          (∀ o, o < Γ.dim + t → F.outVal (Function.update v 0 ε) o = v (1 + o)) →
          Γ.IsEpsSeqProperEqFloor ε (Γ.unflat v)) ∧
        (∀ sel : ℝ → ℕ → ℝ,
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            (∀ k, 1 ≤ k → k < 1 + Γ.dim + t → sel ε k ∈ Set.Icc (0 : ℝ) 1) ∧
            ∀ o, o < Γ.dim + t → F.outVal (Function.update (sel ε) 0 ε) o = sel ε (1 + o)) →
          ∀ xs : Γ.Profile, MapClusterPt xs (𝓝[>] (0 : ℝ)) (fun ε => Γ.unflat (sel ε)) →
            Γ.IsNFProperEqPoint xs) ∧
        (Γ.IsPolymatrix → F.IsPLInParam 0) := by sorry

end ProperEqExtensive
