-- Prove2me | Theorems.hex_36.hex_9d.Thm_CarbonPricingTraffic_section_1_cordon_per_entry_trips_increase
-- name    : CarbonPricingTraffic.section_1_cordon_per_entry_trips_increase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:15:01.228497+00:00
-- url     : https://prove2.me/theorems/369d9aa2-f8f1-559b-ba13-4e6c9afb0636
-- title:
--   Per-entry cordon fees can increase the number of trips into the center
-- statement:
--   In the paper's *per-entry* cordon scheme (Section 1, p. 4, as in Singapore), a path pays the fee each time it enters the city center, i.e. $n_p=|\delta^-(C)\cap p|$ times. Lemma 4.1 guarantees that the total number of **entries** $\sum_p n_px_p$ does not increase with the fee. This theorem shows that the number of **trips** entering the center, $\sum_p m_px_p$ with $m_p=1$ if $p$ enters the center at all, can nevertheless *increase*, even for travel times with a convex potential.
--
--   **Instance.** There are two commodities with demand $1$ each.
--
--   | commodity | path | entries $n_p$ | enters? $m_p$ | travel time |
--   |---|---|---|---|---|
--   | 0 | $A$ | 2 | 1 | $0$ |
--   | 0 | $C$ | 1 | 1 | $x_C+2x_B$ |
--   | 1 | $B$ | 0 | 0 | $2x_C+5x_B$ |
--   | 1 | $D$ | 1 | 1 | $1$ |
--
--   The travel times are affine with symmetric positive definite Jacobian $\begin{pmatrix}1&2\\2&5\end{pmatrix}$ on $(x_C,x_B)$, so they have a convex potential (Definition 4.1).
--
--   **Theorem.**
--
--   1. At fee $\lambda=2/3$, the flow $x_1=(x_A,x_C;x_B,x_D)=(1,0;\tfrac13,\tfrac23)$ is a Wardrop equilibrium of the per-entry scheme.
--   2. At fee $\lambda=1$, the flow $x_2=(0,1;0,1)$ is a Wardrop equilibrium.
--   3. Entries decrease, $\sum n_px_{1,p}=\tfrac83>2=\sum n_px_{2,p}$, but trips into the center increase, $\sum m_px_{1,p}=\tfrac53<2=\sum m_px_{2,p}$.
--
--   Raising the fee makes commodity 0 switch from the double-entry route $A$ to the single-entry route $C$. Route $C$ shares capacity with commodity 1's center-avoiding route $B$, so commodity 1 is pushed onto route $D$ through the center. Hence per-entry pricing does not inherit the trip monotonicity that per-trip pricing enjoys by Lemma 4.1 ([London scheme](p2m:theorem/0692901e-9744-5b5b-b1c6-246c19361160)).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ("Cordon pricing", per-entry vs. per-trip schemes); Lemma 4.1, p. 25; Section 6.3, p. 39

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Per-entry cordon fees can increase the number of trips into the center** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4,
"Cordon pricing", per-entry scheme `g_{i,p} = |δ⁻(C) ∩ p|`; contrast with Lemma 4.1, p. 25, and the
per-trip monotonicity of Section 6.3, p. 39). Two commodities with demand `1` each. Commodity `0`
has path `A` (enters the center twice, travel time `0`) and path `C` (enters once, travel time
`x_C + 2 x_B`); commodity `1` has path `B` (avoids the center, travel time `2 x_C + 5 x_B`) and
path `D` (enters once, travel time `1`). The travel times are affine with a symmetric positive
definite Jacobian, hence have a convex potential. At per-entry fee `2/3` the flow `x₁ = (1, 0; 1/3,
2/3)` is a Wardrop equilibrium and at fee `1` the flow `x₂ = (0, 1; 0, 1)` is one. Raising the fee
lowers the number of entries `∑ n_p x_p` from `8/3` to `2` (as Lemma 4.1 guarantees) but raises the
number of trips entering the center `∑ m_p x_p` from `5/3` to `2`. -/
theorem section_1_cordon_per_entry_trips_increase :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.1 : Fin 2) = 0 then
        (if (ip.2 : Fin 2) = 0 then 0 else x ⟨0, 1⟩ + 2 * x ⟨1, 0⟩)
      else (if (ip.2 : Fin 2) = 0 then 2 * x ⟨0, 1⟩ + 5 * x ⟨1, 0⟩ else 1)
    let n : N.Path → ℝ := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 2 else 1)
      else (if (ip.2 : Fin 2) = 0 then 0 else 1)
    let m : N.Path → ℝ := fun ip =>
      if (ip.1 : Fin 2) = 0 then 1 else (if (ip.2 : Fin 2) = 0 then 0 else 1)
    let x₁ : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 1 else 0)
      else (if (ip.2 : Fin 2) = 0 then 1 / 3 else 2 / 3)
    let x₂ : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    (∃ Φ : N.Flow → ℝ, IsConvexPotential N.feasible Φ τ) ∧
      x₁ ∈ N.WE1 τ n (2 / 3) ∧ x₂ ∈ N.WE1 τ n 1 ∧
      N.G1 n x₁ = 8 / 3 ∧ N.G1 n x₂ = 2 ∧ N.G1 m x₁ = 5 / 3 ∧ N.G1 m x₂ = 2 := by sorry

end CarbonPricingTraffic
