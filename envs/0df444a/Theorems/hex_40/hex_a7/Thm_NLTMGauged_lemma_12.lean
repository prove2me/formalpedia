-- Prove2me | Theorems.hex_40.hex_a7.Thm_NLTMGauged_lemma_12
-- name    : NLTMGauged.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:45.989073+00:00
-- url     : https://prove2.me/theorems/40a7196c-b442-52ce-bff2-a3c5f3d43d83
-- title:
--   Lemma 12 — the cone complex E of 1 − ρ inherits linear distances and constant (co)cycle expansion (abstract complexes)
-- statement:
--   There are constants $c_E,\epsilon_E>0$, independent of $\nu$, such that $\min_{e\in\ker\delta^3_E\setminus\mathrm{Im}\,\delta^2_E}|e|\ge c_Ev_\nu$, $\min_{\gamma\in\ker\partial_{E,j}\setminus\mathrm{Im}\,\partial_{E,j+1}}|\gamma|\ge c_Ev_\nu$ ($j=2,3$), and $\epsilon_{\delta_E}(2),\epsilon_{\delta_E}(3),\epsilon_{\partial_E}(3)\ge\epsilon_E$. Stated abstractly: for a finite field $F$ of characteristic 2 and $K,c,\varepsilon>0$ there are $c_E,\epsilon_E>0$ such that for every cochain complex $C^\bullet$ over $F$ with coordinate bases, every coordinate-permuting chain automorphism $\rho$ and every $v$ with $\dim C^j\le Kv$ ($j\le4$), cohomological distance $\ge cv$ in degrees 2, 3, homological distance $\ge cv$ in degrees 1, 2, 3, $\epsilon_\delta(j)\ge\varepsilon$ ($j=1,2,3$) and $\epsilon_\partial(j)\ge\varepsilon$ ($j=2,3$), the complex $E^j=C^j\oplus C^{j-1}$, $\delta_E(y,x)=(\delta y,y-\rho y+\delta x)$ satisfies Eqs. (124) and (125).
--
--   Differences from the source:
--   - generalization: the complex C^•(X,H) of the paper's family, with ρ the deck action of an element of prime order, and 'constants independent of ν' → every cochain complex over F with coordinate bases and every coordinate-permuting chain automorphism satisfying the stated dimension, distance and expansion bounds; c_E, ε_E depend only on (F, K, c, ε); reason: the paper's family satisfies these bounds uniformly in ν (Appendix B.2/B.4: dimensions Θ(v_ν), linear distances, expansion bounded below), so the uniform abstract statement specializes to it
--   - encoding: min over nontrivial (co)cycles ≥ c_E v_ν; ε_δ = min |δx|/dist(x, ker δ) → every nontrivial (co)cycle has weight ≥ c_E v (NontrivialWeightGE); ∀x ∃k ∈ ker δ, ε|x − k| ≤ |δx| (ExpansionGE); reason: the same bounds, vacuous where the paper's minima are over empty sets
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Lemma 12, p. 24

import Mathlib
import Definitions.hex_1d.hex_98.Def_NLTMGauged_Cone

open Matrix

namespace NLTMGauged

/-- **Lemma 12** (arXiv:2609.40220v1, p. 24), in a declared abstract form. Let `F` be a finite
field of characteristic `2` and `K, c, ε > 0`. There are constants `c_E, ε_E > 0` (depending only
on `K, c, ε`) such that for every cochain complex `C^•` over `F` with coordinate bases, every
coordinate-permuting chain automorphism `ρ` and every size parameter `v` with
`dim C^j ≤ K v` (`j ≤ 4`), cohomological distance `≥ c v` in degrees `2, 3`, homological distance
`≥ c v` in degrees `1, 2, 3`, `ε_δ(j) ≥ ε` (`j = 1, 2, 3`) and `ε_∂(j) ≥ ε` (`j = 2, 3`), the
modified complex `E^j = C^j ⊕ C^{j−1}`, `δ_E(y, x) = (δy, y − ρy + δx)` satisfies Eq. (124):
`min_{e ∈ ker δ³_E \ Im δ²_E} |e| ≥ c_E v` and `min_{γ ∈ ker ∂_{E,j} \ Im ∂_{E,j+1}} |γ| ≥ c_E v`
(`j = 2, 3`), and Eq. (125): `ε_{δ_E}(2), ε_{δ_E}(3), ε_{∂_E}(3) ≥ ε_E`. -/
theorem lemma_12 (F : Type) [Field F] [Fintype F] [CharP F 2] (K c ε : ℝ) (hK : 0 < K)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ cE εE : ℝ, 0 < cE ∧ 0 < εE ∧
      ∀ (C : CochainCx F) (ρ : (j : ℕ) → Equiv.Perm (Fin (C.dim j))) (v : ℕ),
        (∀ j, C.d (j + 1) * C.d j = 0) →
        (∀ j (x : Fin (C.dim j) → F),
          C.d j *ᵥ (permMat (ρ j) *ᵥ x) = permMat (ρ (j + 1)) *ᵥ (C.d j *ᵥ x)) →
        (∀ j ≤ 4, (C.dim j : ℝ) ≤ K * v) →
        -- cohomological distances in degrees 2, 3
        NontrivialWeightGE (C.d 1) (C.d 2) (c * v) → NontrivialWeightGE (C.d 2) (C.d 3) (c * v) →
        -- homological distances in degrees 1, 2, 3 (`∂_j = (δ^{j−1})ᵀ`)
        NontrivialWeightGE (C.d 1)ᵀ (C.d 0)ᵀ (c * v) →
        NontrivialWeightGE (C.d 2)ᵀ (C.d 1)ᵀ (c * v) →
        NontrivialWeightGE (C.d 3)ᵀ (C.d 2)ᵀ (c * v) →
        -- cocycle expansions `ε_δ(1), ε_δ(2), ε_δ(3)` and cycle expansions `ε_∂(2), ε_∂(3)`
        ExpansionGE (C.d 1) ε → ExpansionGE (C.d 2) ε → ExpansionGE (C.d 3) ε →
        ExpansionGE (C.d 1)ᵀ ε → ExpansionGE (C.d 2)ᵀ ε →
        -- Eq. (124)
        NontrivialWeightGE (coneMat C ρ 1) (coneMat C ρ 2) (cE * v) ∧
        NontrivialWeightGE (coneMat C ρ 1)ᵀ (coneMat C ρ 0)ᵀ (cE * v) ∧
        NontrivialWeightGE (coneMat C ρ 2)ᵀ (coneMat C ρ 1)ᵀ (cE * v) ∧
        -- Eq. (125)
        ExpansionGE (coneMat C ρ 1) εE ∧ ExpansionGE (coneMat C ρ 2) εE ∧
        ExpansionGE (coneMat C ρ 1)ᵀ εE := by sorry

end NLTMGauged
