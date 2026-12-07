-- Prove2me | Theorems.hex_34.hex_3c.Thm_SqueezeSense_lemma_24
-- name    : SqueezeSense.lemma_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:06.890959+00:00
-- url     : https://prove2.me/theorems/343c5ca9-2b6f-56c1-b08a-c10aad36d2d0
-- title:
--   Lemma 24 — the simplified access model
-- statement:
--   Any Gaussian protocol with squeezing bounded by $z\ge1$ sensing the piecewise-constant signal over a total sensing time $S$ can be simulated by the simplified access model: adaptively, the learner chooses intervals satisfying Condition 1, 2 or 3 and admissible rotation coefficients $a^{(k)},b^{(k)}$, and receives samples of
--   $$\mathcal N\Big[\begin{pmatrix}a^{(k)}\cdot m^{(k)}\\ b^{(k)}\cdot m^{(k)}\end{pmatrix},\frac{\mathbb 1_2}{10z^2}\Big],$$
--   $m^{(k)}$ the signal on the $k$-th interval, the last interval ending by $S$. Formally: there is a full-time tree of depth $\lceil S/T\rceil$ blocks, all of whose experiments ending after $S$ carry zero coefficients, whose answer has, for every coefficient sequence, the same distribution as the original protocol's.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: the simplified access model over [0, T_sensing] → a full-time tree of depth ⌈T_sensing/T⌉ blocks (Section H.4) whose experiments ending after T_sensing have zero rotation coefficients; reason: this is the paper's own tree representation of the simplified model; zero-coefficient padding carries no information
--   - reading: 'can be simulated by' → for every coefficient sequence m and every reward g of the answer, the tree's expected reward (integral over transcripts of leaf density × reward) equals the protocol's; reason: simulation means equality of the answer distribution conditioned on the signal, as in the proof
--   - reading: the learner of the access model chooses intervals and coefficients → the tree may also draw internal uniform samples (coin nodes); reason: the paper's simulation post-processes with fresh randomness (Lemmas 6, 23) and randomized protocols must be simulated
-- source:
--   arXiv:2609.38678v1, Lemma 24, p. 54

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_9e.hex_c9.Def_SqueezeSense_Simplified

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 24 (simplified access model): every Gaussian protocol with squeezing bounded by `z ≥ 1`
sensing the piecewise-constant signal over the sensing time `S` can be simulated by a protocol of
the simplified access model over `[0, S]`, represented as a full-time tree of depth `⌈S/T⌉` blocks
whose experiments satisfy Conditions 1–3, return samples of `N[(a·m, b·m), 1₂/(10z²)]`, and carry
no signal after time `S`: for every coefficient sequence `m` and every reward `g` of the answer,
the expected reward of the simulation equals that of the original protocol. -/
theorem lemma_24 (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) {α : Type} (S : ℝ) (G : GTree α)
    (hG : IsGaussProtocol z S stepSig G) :
    ∃ F : FTree T α, F.Valid S ⌈S / T⌉₊ 0 ∧
      ∀ (m : ℕ → ℝ) (g : α → ENNReal),
        fInt (fun l => ENNReal.ofReal (F.dens (vz z) m 0 l) * F.ansVal g l) =
          G.acc (stepSig m) g 0 := by sorry

end SqueezeSense
