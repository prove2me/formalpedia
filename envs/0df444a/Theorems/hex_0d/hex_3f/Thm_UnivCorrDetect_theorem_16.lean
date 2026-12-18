-- Prove2me | Theorems.hex_0d.hex_3f.Thm_UnivCorrDetect_theorem_16
-- name    : UnivCorrDetect.theorem_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:56.494353+00:00
-- url     : https://prove2.me/theorems/0d3faa8a-4244-503d-ae15-a5d5877e540c
-- title:
--   Theorem 16 — universal entanglement-assisted classical communication
-- statement:
--   Let $A$, $B$, $C$ be finite-dimensional systems, $\theta_{AC}$ a bipartite state, and $R$ a real rate. There is a single sequence of entanglement-assisted codes for $n$ uses with $M_n=\lceil2^{nR}\rceil$ messages, depending only on $\theta_{AC}$ and $R$ and not on the channel. For every quantum channel $N:\mathcal D(\mathcal H_A)\to\mathcal D(\mathcal H_B)$ with $R<I(B:C)_{(N\otimes\mathrm{id}_C)(\theta)}$ and every $\varepsilon>0$, for all large $n$,
--   $$1-\operatorname{Tr}[\Lambda^m(N^{\otimes n}\circ\mathcal E^m)(\theta^{(n)}_{EC})]\le\varepsilon\quad\text{for every message }m.$$
--
--   Differences from the source:
--   - generalization: R > 0 (Definition 15) → any real R; reason: for R ≤ 0, M_n = 1 and the decoder Λ = I has error 0
--   - reading: rate R with 2^(n·rate) messages → ⌈2^(n·rate)⌉ messages (msgCount); reason: rates are real; the ceiling gives at least 2^(n·rate) messages and agrees whenever 2^(n·rate) is an integer
--   - reading: a fixed encoder-decoder pair; shared state θ_EC in the need-to-know list → one code sequence (shared state, encoders, decoders) chosen from θ_AC and R before N; its shared state is part of the code; reason: Definition 15 includes the shared state in the code; θ_AC and θ_EC denote the resource (the proof shares nM_n copies of θ_AC)
--   - encoding: CPTP maps → Kraus families (published WildeQIT.QChannel); reason: Choi–Kraus theorem: the same class of maps in finite dimension
--   - encoding: I(A:B)_ρ := D(ρ_AB‖ρ_A⊗ρ_B) (Eq. (5)) → S(A)+S(B)−S(AB) in bits (published DattaDiscord.mutualInfo); reason: the paper's own identity (5); equal for every state
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Theorem 16, p. 16

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_d3.hex_2d.Def_UnivCorrDetect_EACode
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo

namespace UnivCorrDetect

/-- arXiv:2609.29954v1, Theorem 16, p. 16. Universal entanglement-assisted classical
communication: for finite `A`, `B`, `C`, a bipartite state `θ_{AC}` and a rate `R` there is one
sequence of entanglement-assisted codes with `⌈2^{nR}⌉` messages, depending only on `θ_{AC}` and
`R` (not on the channel), whose maximal error over messages tends to `0` for every quantum channel
`N : D(H_A) → D(H_B)` with `R < I(B:C)_{(N ⊗ id_C)(θ)}`. -/
theorem theorem_16 (A B C : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (θ : Matrix (A × C) (A × C) ℂ)
    (hθ : QAlgorithms.IsDensityMatrix θ) (R : ℝ) :
    ∃ code : (n : ℕ) → EACode A B n (msgCount R n),
      ∀ N : WildeQIT.QChannel A B, R < DattaDiscord.mutualInfo (chanApplyId N θ) →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m, (code n).error N m ≤ ε := by sorry

end UnivCorrDetect
