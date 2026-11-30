-- Prove2me | Theorems.hex_12.hex_55.Thm_OAI_EntropyPhotonNumber_Herglotz_compactDen_ne_zero
-- name    : OAI.EntropyPhotonNumber.Herglotz.compactDen_ne_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:14:47.08565+00:00
-- url     : https://prove2.me/theorems/1255efdd-64e9-4ecc-acbd-61df54a4b43d
-- title:
--   The denominator $1+(s-1)t$ has no zero for $t\in[0,1]$ when $\operatorname{Im}s>0$ or $\operatorname{Re}s>0$
-- statement:
--   Let $t\in[0,1]$ and let $s\in\mathbb{C}$ satisfy $\operatorname{Im}s>0$ or $\operatorname{Re}s>0$. Then
--   $$
--   1+(s-1)\,t\neq0 .
--   $$
--
--   The expression $1+(s-1)t=(1-t)+ts$ is the convex combination of $1$ and $s$ with weight $t$, so the statement says that the segment from $1$ to $s$ avoids $0$ when $s$ lies in the open upper half-plane or the open right half-plane. It guarantees that the kernels $w/(1+(s-1)t)$ used in the compact Stieltjes-type representations are well defined, bounded and continuous on these regions.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/Herglotz.lean#L743-L759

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

theorem OAI.EntropyPhotonNumber.Herglotz.compactDen_ne_zero {t : ℝ} (ht : t ∈ Icc 0 1) {s : ℂ}
    (hs : 0 < s.im ∨ 0 < s.re) : 1 + (s - 1) * (t : ℂ) ≠ 0 := by sorry
