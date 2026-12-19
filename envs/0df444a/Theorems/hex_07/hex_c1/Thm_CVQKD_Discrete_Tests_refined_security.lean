-- Prove2me | Theorems.hex_07.hex_c1.Thm_CVQKD_Discrete_Tests_refined_security
-- name    : CVQKD.Discrete.Tests.refined_security
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:48.262385+00:00
-- url     : https://prove2.me/theorems/07c1e971-7e5f-5a4d-8892-756984d327d0
-- title:
--   Finite-key composable security of discrete-modulation CVQKD (interval-endpoint covariance bound)
-- statement:
--   Consider a prepare-and-measure discrete-modulation continuous-variable quantum key distribution (CVQKD) protocol over $n \ge 4$ optical signals ($4 \mid n$), with an $m$-state coherent constellation $C = (p_i, \alpha_i)_{i \in \mathrm{Fin}\,m}$, a continuous invertible mixing map $M$ on the $m$-level Hilbert space, an arbitrary joint quantum attack modeled as a block channel $N$ into an arbitrary separable adversarial Hilbert space $E$, a fixed public reconciliation code $D$ with $t$ parity-check bits and quantization $q$, and explicit classical parameter-estimation and energy tests $P$ on the full continuous measurement record.
--
--   Let $K \in \mathbb{N}$, $j \ge 1$, and $\eta \in (0, 1)$ satisfy the Gaussian de Finetti scalar-tail condition $\mathrm{errorBound}(n, K + j - 1, \eta) < 1$. Let $u, v \in \mathbb{R}$, $R > 0$, and $\delta \ge 0$ be filter parameters such that the enclosing-interval covariance test $\mathrm{IntervalTest}(n, \eta, R, \delta, (P.\mathrm{removed}(u, v))^c)$ holds on all kept parameter matrices $\Lambda$ in the truncated domain. Suppose verification uses a two-universal hash family $(w, \mathrm{tag})$ producing $r$-bit tags ($|\mathrm{Tag}| = 2^r$), privacy amplification uses a two-universal hash family $(p, h)$ producing $\ell$-bit keys ($|\mathrm{Key}| = 2^\ell$, with $\mathrm{Key}$ nonempty), and for $\varepsilon > 0$ the extractable key length satisfies
--
--   $$\ell \le 2n - \log_2\!\bigl(\mathrm{radialFactor}(n, K, j, \eta, R, \mathrm{samplingMap}(C, M))\bigr) - t - r - 2\log_2\!\left(\frac{1}{\varepsilon}\right).$$
--
--   Then the flagged real-protocol output $\rho_{\mathrm{real}}$ and ideal-protocol output $\rho_{\mathrm{ideal}}$ on Eve's separable system $E$ together with the full public classical transcript (including abort branches, verification tags, and hash seeds) are both positive trace-class states of total trace $1$ satisfying the composable trace-distance security bound
--
--   $$\frac{1}{2}\,\|\rho_{\mathrm{real}} - \rho_{\mathrm{ideal}}\|_1 \le 2^{-r} + P.\mathrm{radialLoss}(K, j, \eta, u, v, \delta) + \frac{\varepsilon}{2}.$$
--
--   This is the main end-to-end finite-key composable security theorem for discrete-modulation CVQKD without active global symmetrization. It reduces the security of the full protocol under arbitrary coherent attacks on an infinite-dimensional separable Eve to scalar interval-endpoint inequalities that can be evaluated explicitly for concrete constellations such as 64-QAM.
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Tests.refined_security` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`. All continuous measurements, public classical records, abort branches, separable Eve, constants, and the $\frac{1}{2}\|\cdot\|_1$ trace-distance convention are preserved exactly; only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` are used. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Refined/Security.lean#L63-L78

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_5b.hex_68.Def_CVQKD_Discrete_Abort_Complete
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_72.hex_18.Def_CVQKD_Discrete_Correction_Box
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_6d.hex_70.Def_CVQKD_Discrete_Refined_Coupling
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K j : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

theorem CVQKD.Discrete.Tests.refined_security [Nonempty Key] (D : Code n m t q) (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (hj : 0 < j) (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hcost : IntervalTest n η R δ (P.removed u v)ᶜ)
    (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag) (hv : TwoUniversal w tag)
    (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → RawTargets n → Key) (hh : TwoUniversal p h)
    (ell r : ℕ) (hkey : Fintype.card Key = 2^ell)
    (htag : Fintype.card Tag = 2^r) {ε : ℝ} (hε : 0 < ε)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) -
      Real.logb 2 (radialFactor n K j η R (samplingMap C M)) -
      (t : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / ε)) :
    DiscreteSecurity C N D P.score w hw tag p h
      (((2 : ℝ)^r)⁻¹ + P.radialLoss K j η u v δ + ε/2) := by sorry
