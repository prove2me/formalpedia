-- Prove2me | Theorems.hex_13.hex_22.Thm_CatalanHashing_Dynamic_graveyard_window_kernels
-- name    : CatalanHashing.Dynamic.graveyard_window_kernels
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T14:00:13.073152+00:00
-- url     : https://prove2.me/theorems/1322616a-50b7-56fd-970f-a26d1bbb5fe7
-- title:
--   Component search certificates and stopping distances for a graveyard window
-- statement:
--   For the buffered parameters of Theorem 1.4, construct a table representation, ordinary update and maintenance programs, a rebuild image, and three search components for the resident, insertion, and deletion tables. These choices must serve every valid oblivious trace. The search components inspect prefixes of a common-home scan with $H=\lceil 1/\varepsilon\rceil$ static cells and four auxiliary cells per round.
--
--   On every query, almost surely, each completed insertion or static answer agrees with its component of the window state. A deletion-descriptor hit with a clear collision bit must certify absence from the live static table. Every positive answer must have a decisive prefix. These conditions include outcomes with resident fingerprint collisions.
--
--   In every eligible window provide lengths $a_i,u_i$. On collision-free snapshots a query that runs $r$ rounds must have $Hr\le a_i$ and $r\le u_i$. Its subsequent maintenance must fit the same home and lengths. An update needs a common-home cover of its own accesses. The expected sum of $a_i+1+H(u_i+1)$, charged only at collision-free snapshots, must be bounded by a uniform constant times the sum of the operation budgets. This leaves the table invariants and scan estimates of §§8.1–8.2, including the amortized insertion-table analysis.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §§8.1–8.2, especially Lemma 8.3; round-based formulation for the mission's cell model. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_6b.hex_f2.Def_CatalanHashing_Dynamic_WindowKernels

open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic

open BufferedRows WindowRouting WindowKernels

/-- Ordinary search programs and a pure rebuild image for deterministic volume windows. -/
theorem graveyard_window_kernels :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 4096 ≤ L ∧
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
              ∃ a u : Fin σ.length → Omega w → ℕ,
                (∀ᵐ ω ∂(omegaMeasure w), ∀ i ∈ I,
                  ω ∉ bad N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) →
                    budgetAt P ⌈1/ε⌉₊ hm ⌈ε*N/L⌉₊ (globalAllowance N cg) σ ω i (a i ω) (u i ω)) ∧
                (∫⁻ ω, ∑ i ∈ I,
                  (goodCharge N (keys (stateAt ⌈ε*N/L⌉₊ σ i.val).base) ω
                    (a i ω + 1 + ⌈1 / ε⌉₊ * (u i ω + 1)) : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                  (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
