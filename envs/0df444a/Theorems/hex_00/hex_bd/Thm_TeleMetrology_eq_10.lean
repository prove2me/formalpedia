-- Prove2me | Theorems.hex_00.hex_bd.Thm_TeleMetrology_eq_10
-- name    : TeleMetrology.eq_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:08.735779+00:00
-- url     : https://prove2.me/theorems/00bd64c3-b255-52d6-9fe4-1a73abfe3f7d
-- title:
--   Eq. (10): $\mathrm{Var}(w)\ge w^2/n$ for the additive-noise Gaussian channel, with Eqs. (80)-(81) (corrected: QCRB regularity)
-- statement:
--   Let $\mathcal E_w$ be the single-mode additive-noise Gaussian channel $V\mapsto V+wI$ (first moments unchanged), for every $w>0$; parameter set $(0,\infty)$. For every $w>0$ and $n\ge1$:
--   (a) (Eq. (80)) for every $\mu>1/2$ the QFI of $w'\mapsto\rho^\mu_{\mathcal E_{w'}}$ at $w$ is $B(w,\mu)=8\mu/(8w^2\mu+4w)$;
--   (b) (Eq. (81)) the adaptive QFI over energy-bounded protocols is $\bar I^n_w=n/w^2$; the limits $G(w')=\lim_\mu F(\rho^\mu_{\mathcal E_w},\rho^\mu_{\mathcal E_{w'}})$ exist and $\limsup_{w'\to w}8[1-G(w')]/(w'-w)^2=1/w^2$;
--   (c) (Eq. (10)) for every valid energy-bounded adaptive protocol and every real-valued measurement of its output giving an estimate of $w$ that is locally unbiased at $w$ with second moment continuous at $w$, $\mathrm{Var}(w)\ge w^2/n$.
--
--   Differences from the source:
--   - encoding: additive-noise Gaussian channel V → V + wI → Kraus operators whose action on characteristic functions is χ_ρ(α)·e^{−w|α|²} (IsAdditiveNoise); reason: a characteristic function determines the operator, so this fixes the channel; vacuum covariance I/2
--   - reading: 8[1 − F(ρ_θ, ρ_{θ+dθ})]/dθ² with infinitesimal dθ (Eqs. (1), (7)) → limsup of 8(1 − F(ρ_θ, ρ_θ'))/(θ' − θ)² as θ' → θ inside Θ \ {θ}, valued in [0, ∞] (qfiOf); reason: the paper's expression whenever the limit exists; the limsup needs no differentiability and makes the identities exact
--   - encoding: Var(θ) ≥ 1/Ī^n_θ for the estimate obtained by measuring the output (p. 2) → a real-valued measurement is an affine map from states to Borel probability measures on ℝ (a POVM on ℝ); the bound is written (Ī^n_θ)⁻¹ ≤ Var in [0, ∞] with 1/∞ = 0; θ must be an accumulation point of Θ; reason: Lean convention; at an isolated point of Θ no derivative of the mean is defined, and with Ī = ∞ the product form Ī·Var ≥ 1 would fail at Var = 0
--   - correction: QCRB quoted from [1, 2] for an unbiased estimator, without regularity conditions → the estimator is locally unbiased at θ (finite second moments near θ, mean θ at θ, derivative of the mean 1) and its second moment is continuous at θ; reason: standard regularity of the Cramér-Rao bound (the paper quotes the QCRB [1, 2] and notes discontinuities of fidelity and QFI at border points, PDF 19); the continuity premise controls the variance at θ + dθ in the fidelity form of the bound. Excluded cases: estimators whose second moment jumps at θ
--   - generalization: bosonic adaptive protocols with registers bounded in energy by N(n) for any θ and µ (PDF 8), and Ī^n_θ including the energy-unbounded asymptotic protocols (PDF 11) → BProtocol with registers made of a finite-dimensional system and finitely many modes, channels given by Kraus operators; EnergyBounded bounds, for each parameter value t, the mean photon number of every state fed into a probing by a finite N(t); Ī^n_θ = sup over valid energy-bounded protocols (each TMSV protocol of a finite-energy family is one); reason: the paper's class is contained in this one, so the variance bounds for every energy-bounded protocol generalize the paper's; the proof, Eqs. (27)-(33), (44), compares states only at the parameter values involved; a bound uniform over an unbounded parameter set would exclude the TMSV protocols themselves (for w ∈ (0, ∞) the register energy after one probing grows with w), whose limit performance the paper includes in Ī^n_θ; with the per-parameter bound they belong to the class and the supremum is the paper's
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (10), p. 3

import Mathlib
import Definitions.hex_73.hex_7e.Def_TeleMetrology_Gaussian

open Filter Topology MeasureTheory
open scoped ENNReal

namespace TeleMetrology

/-- **Eq. (10)**, p. 3 (arXiv:1609.02160v3), with Eqs. (79)–(81), p. 14: let `E w` be the
single-mode additive-noise Gaussian channel `V ↦ V + wI` for every `w > 0`. For every `w > 0`
and `n ≥ 1`:
(a) (Eq. (80)) for every TMSV energy `µ > 1/2`, the QFI of `w' ↦ ρ^µ_{E_{w'}}` at `w` is
`8µ/(8w²µ + 4w)`;
(b) (Eq. (81)) the adaptive QFI over energy-bounded protocols is `n/w²`, and the asymptotic
Choi QFI `8[1 − lim_µ F(ρ^µ_{E_w}, ρ^µ_{E_{w'}})]/(w' − w)²` (the µ-limits exist) has limsup
`1/w²`;
(c) (Eq. (10)) every locally unbiased estimate of `w` from any valid energy-bounded adaptive
protocol (second moment continuous at `w`) has `Var(w) ≥ w²/n`. -/
theorem eq_10 (E : ℝ → ℕ → Matrix (Fock 1) (Fock 1) ℂ) (hE : ∀ t > 0, IsAdditiveNoise (E t) t)
    (w : ℝ) (hw : 0 < w) (n : ℕ) (hn : 1 ≤ n) :
    (∀ mu : ℝ, 1 / 2 < mu →
      bqfi (Set.Ioi 0) (fun t => choiMu mu (E t)) w =
        ENNReal.ofReal (8 * mu / (8 * w ^ 2 * mu + 4 * w))) ∧
    bAdaptiveQFI (Set.Ioi 0) E n w = ENNReal.ofReal (n / w ^ 2) ∧
    (∃ G : ℝ → ℝ,
      (∀ t > 0, Tendsto (fun mu => fidOp (choiMu mu (E w)) (choiMu mu (E t))) atTop (𝓝 (G t))) ∧
      qfiOf (Set.Ioi 0) w G = ENNReal.ofReal (1 / w ^ 2)) ∧
    (∀ P : BProtocol 1 1 n, P.IsValid → P.EnergyBounded (fun t : Set.Ioi (0 : ℝ) => E t) →
      ∀ law : Matrix (Reg P.kOut P.MOut) (Reg P.kOut P.MOut) ℂ → Measure ℝ,
        IsRealMeasurementOn IsDensityOp law →
        IsLocallyUnbiased (Set.Ioi 0) law (fun t => P.output (E t)) w →
        SecondMomentContinuous (Set.Ioi 0) law (fun t => P.output (E t)) w →
        w ^ 2 / n ≤ estVar law (fun t => P.output (E t)) w) := by sorry

end TeleMetrology
