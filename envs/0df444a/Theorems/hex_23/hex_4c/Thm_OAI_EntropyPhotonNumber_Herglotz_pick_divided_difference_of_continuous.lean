-- Prove2me | Theorems.hex_23.hex_4c.Thm_OAI_EntropyPhotonNumber_Herglotz_pick_divided_difference_of_continuous
-- name    : OAI.EntropyPhotonNumber.Herglotz.pick_divided_difference_of_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:16:03.793998+00:00
-- url     : https://prove2.me/theorems/234c13e9-6ae5-4210-a47c-cfdbb78b6583
-- title:
--   Divided differences at $s=1$ of a Pick function with real continuous boundary values on $(0,\infty)$
-- statement:
--   **Notation.** Let $\Theta=[0,2\pi]$ with its Borel $\sigma$-algebra, and for $\theta\in\Theta$ write $\zeta_\theta=e^{i\theta}$ and $h_\theta=\max(0,\operatorname{Im}\zeta_\theta)$. Define the continuous functions
--   $$
--   t(\theta)=\frac{1-\operatorname{Re}\zeta_\theta+h_\theta}{2(1+h_\theta)}\in[0,1],\qquad w(\theta)=\frac{1}{1+h_\theta}\in(0,1].
--   $$
--   For a finite Borel measure $\mu$ on $\Theta$ and $s\in\mathbb{C}$ put
--   $$
--   K_\mu(s)=\int_\Theta\frac{w(\theta)}{1+(s-1)\,t(\theta)}\,d\mu(\theta).
--   $$
--
--   **Theorem.** Let $P:\mathbb{C}\to\mathbb{C}$ be holomorphic on the open upper half-plane $\mathbb{H}=\{s:\operatorname{Im}s>0\}$ with $\operatorname{Im}P(s)\ge0$ for $s\in\mathbb{H}$ (a Pick, or Nevanlinna, function). Assume that for every real $x>0$, $P$ is continuous at $x$ (as a function on $\mathbb{C}$) and $P(x)$ is real. Then there is a finite Borel measure $\mu$ on $\Theta$ such that
--   $$
--   P(s)-P(1)=(s-1)\,K_\mu(s)\qquad\text{for all }s\in\mathbb{H}.
--   $$
--
--   This is a Herglotz–Nevanlinna representation adapted to functions that are real on the positive axis. The difference quotient $(P(s)-P(1))/(s-1)$ is written as an integral of the kernels $w/(1+(s-1)t)$, whose parameters $t$ lie in the compact interval $[0,1]$. It is the analytic input for the Stieltjes-type representations used in the interpolation step of the entropy photon-number inequality.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/Herglotz.lean#L860-L895

import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_75.hex_41.Def_OAI_MathematicalPhysics_Fock_Beam
import Definitions.hex_e7.hex_b6.Def_OAI_Analysis_QuantumTrace_Basic
import Definitions.hex_9d.hex_df.Def_OAI_MathematicalPhysics_Fock_Operators
import Definitions.hex_28.hex_a1.Def_OAI_InformationTheory_PhotonNumber_Gibbs
import Definitions.hex_ab.hex_db.Def_OAI_Analysis_TensorLp
import Definitions.hex_15.hex_29.Def_OAI_InformationTheory_PhotonNumber_BeamTrace
import Definitions.hex_71.hex_cc.Def_OAI_InformationTheory_PhotonNumber_Functions
import Definitions.hex_c0.hex_41.Def_OAI_Analysis_DiagonalForms
import Definitions.hex_f0.hex_ab.Def_OAI_InformationTheory_PhotonNumber_ThermalMetric
import Definitions.hex_4f.hex_3d.Def_OAI_InformationTheory_PhotonNumber_BeamForms
import Definitions.hex_e0.hex_49.Def_OAI_InformationTheory_PhotonNumber_Generator
import Definitions.hex_44.hex_8d.Def_OAI_InformationTheory_PhotonNumber_SpectralLog
import Definitions.hex_78.hex_04.Def_OAI_InformationTheory_PhotonNumber_Continuity
import Definitions.hex_58.hex_64.Def_OAI_InformationTheory_PhotonNumber_Entropy
import Definitions.hex_db.hex_73.Def_OAI_InformationTheory_PhotonNumber_GibbsVariational
import Definitions.hex_57.hex_37.Def_OAI_Analysis_Herglotz

open OAI OAI.EntropyPhotonNumber OAI.EntropyPhotonNumber.Herglotz
open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate
open scoped BigOperators
open MvPolynomial
open scoped BigOperators ComplexConjugate Classical
open Submodule
open ContinuousLinearMap
open scoped ENNReal
open Set Filter Topology Complex MeasureTheory
open Set Filter Topology Complex Metric
open MeasureTheory Set Filter Topology Complex Metric InnerProductSpace
open scoped ENNReal NNReal
attribute [local instance] OAI.EntropyPhotonNumber.Herglotz.instMeasureSpaceElemRealAngle

theorem OAI.EntropyPhotonNumber.Herglotz.pick_divided_difference_of_continuous {P : ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P {s | 0 < s.im})
    (hn : ∀ s : ℂ, 0 < s.im → 0 ≤ (P s).im)
    (hR : ∀ x : ℝ, 0 < x → ContinuousAt P (x : ℂ) ∧ (P (x : ℂ)).im = 0) :
    ∃ μ : FiniteMeasure Angle, ∀ s : ℂ, 0 < s.im →
      P s - P 1 = (s - 1) * compactIntegral μ s := by sorry
