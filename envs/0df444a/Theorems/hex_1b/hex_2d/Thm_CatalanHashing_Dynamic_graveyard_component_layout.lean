-- Prove2me | Theorems.hex_1b.hex_2d.Thm_CatalanHashing_Dynamic_graveyard_component_layout
-- name    : CatalanHashing.Dynamic.graveyard_component_layout
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T14:24:14.230497+00:00
-- url     : https://prove2.me/theorems/1b2d0a5f-d381-5e6e-968d-a6b807ee286b
-- title:
--   Resident, deletion, and insertion table representation with component scan deadlines
-- statement:
--   For every $\delta>0$ construct uniform table parameters and a single layout, with ordinary updates, a query-maintenance routine, component inspections, and a boundary rebuild image. On every valid trace, completed component answers must be sound and each positive query must have a decisive prefix, including on outcomes with a fingerprint collision.
--
--   For a good resident snapshot, let $H=\lceil1/\varepsilon\rceil$, $X$ be the applicable resident ARCH cost and $D$ the first-empty offset for the deleted unit records. At every inspected round $j\ge\beta_i$ the insertion component is complete. When there is no live insertion, every round $j\ge F(\lfloor X/H\rfloor+D+1)$ reports a completed resident search or a deletion descriptor match with a clear collision bit. Query maintenance fits its own two scan lengths $a_i,u_i$ from this home. Updates may also spend the two comparison scans within their footprint bound.
--
--   The remaining amortized estimate per eligible window is for the collision-free sum of $a_i+1+H(u_i+\beta_i+1)$. It covers the insertion table, its query maintenance, and update work outside the two comparisons. This is a representation and low-load buffer obligation. The parent supplies the expected ARCH and first-empty costs and combines the component deadlines.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§4, 7.2 and 8.1–8.2, in particular the deletion-table scans and Lemma 8.3. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges

open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic

open BufferedRows WindowRouting WindowKernels WindowCharges

/-- Implement the component layout with a collision-free pointwise comparison to ARCH and unit-record runs. -/
theorem graveyard_component_layout :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg F : ℕ, 4096 ≤ L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1/2 → (L : ℝ) < ε*N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
      ∀ G S : ℕ, ∀ powG : (∃ k : ℕ, G = 2^k), 0 < S →
        64 * ⌈ε*N/L⌉₊ ≤ G → G ≤ 128 * ⌈ε*N/L⌉₊ →
        slots G S ≤ N → (1-ε)*N ≤ (1-ε/2)*(G*S : ℕ) →
        ∃ P : Tables G S w (b+2),
          let hm : 0 < slots G S := by
            unfold slots
            obtain ⟨k,rfl⟩ := powG
            positivity
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ᵐ ω ∂(omegaMeasure w), ∀ i : Fin σ.length, ∀ k : Key w, σ[i] = .query k →
              certificatesAt P ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i k) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε*N/L⌉₊ σ e
              64 * (∑ i ∈ I, σ[i].rebuildWords) ≤ G →
              ∃ a u β : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) →
                    componentAt P ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i
                      (a i ω) (u i ω) (β i ω)
                      (deadline G S ⌈1/ε⌉₊ F (stateAt ⌈ε*N/L⌉₊ σ i)
                        (liveBefore σ i) σ[i] ω)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i).base) ω
                    (a i ω + 1 + ⌈1/ε⌉₊ * (u i ω + β i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
