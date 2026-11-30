-- Prove2me | Theorems.hex_09.hex_3a.Thm_OAI_EntropyPhotonNumber_four_weight_interpolation
-- name    : OAI.EntropyPhotonNumber.four_weight_interpolation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:22:25.81103+00:00
-- url     : https://prove2.me/theorems/093a8185-7590-4a02-a46e-5e1af96886af
-- title:
--   Four-weight interpolation for comparison systems: from $mf(x)e^{\pm x}$ and $mf(y)e^{\pm y}$ to $mf(x)f(y)/f(x+y)$
-- statement:
--   Let $f(x)=x/\sinh x$ for $x\neq0$ and $f(0)=1$.
--
--   **Comparison systems.** A comparison system $S$ consists of:
--   - a parameter set $P$, a source index set $I$ and a target index set $J$, with labelling maps $\pi_I:I\to P$ and $\pi_J:J\to P$;
--   - a complex vector space $\mathcal T$ of test vectors $z\in\mathbb{C}^I$, such that every $z\in\mathcal T$ has $\sum_i|z_i|^2<\infty$, takes nonzero values only on indices whose labels lie in a finite subset of $P$, and $\mathcal T$ is closed under multiplication $z_i\mapsto g(\pi_I(i))z_i$ by any function $g:P\to\mathbb{C}$;
--   - a linear map $M:\mathcal T\to\mathbb{C}^J$.
--
--   A weight $v:P\to\mathbb{R}$ satisfies the **comparison inequality** for $S$ if for every test vector $z$ and every finite set $F\subseteq J$
--   $$
--   \sum_{j\in F}v(\pi_J(j))\,|(Mz)_j|^2\le\sum_{i\in I}v(\pi_I(i))\,|z_i|^2 .
--   $$
--
--   **Theorem.** Let $m,x,y:P\to\mathbb{R}$ with $m(p)>0$ for all $p$. If each of the four weights
--   $$
--   m\,f(x)\,e^{x},\qquad m\,f(x)\,e^{-x},\qquad m\,f(y)\,e^{y},\qquad m\,f(y)\,e^{-y}
--   $$
--   (evaluated pointwise in $p$) satisfies the comparison inequality for $S$, then so does the weight
--   $$
--   p\longmapsto\frac{m(p)\,f(x(p))\,f(y(p))}{f\bigl(x(p)+y(p)\bigr)} .
--   $$
--
--   This is an interpolation theorem for weighted operator inequalities. Four "corner" weights control the mixed weight $mf(x)f(y)/f(x+y)$, which is what the entropy photon-number argument needs to combine estimates for the two input ports of the beam splitter.
--
--   **Formalization Note** A comparison system is the structure `DiagonalForms.System P I J` and the comparison inequality is `S.Comparison v`. The target weight is `fourWeightTarget (m p) (x p) (y p)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/PhotonNumber/Interpolation.lean#L631-L665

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
import Definitions.hex_9e.hex_0a.Def_OAI_InformationTheory_PhotonNumber_Interpolation

open OAI OAI.EntropyPhotonNumber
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
open Filter Topology
open DiagonalForms.System MeasureTheory Set Filter Topology Herglotz

theorem OAI.EntropyPhotonNumber.four_weight_interpolation {P I J : Type*} (S : DiagonalForms.System P I J)
    (m x y : P → ℝ) (hm : ∀ p, 0 < m p)
    (hxP : S.Comparison (fun p => m p*f (x p)*Real.exp (x p)))
    (hxM : S.Comparison (fun p => m p*f (x p)*Real.exp (-x p)))
    (hyP : S.Comparison (fun p => m p*f (y p)*Real.exp (y p)))
    (hyM : S.Comparison (fun p => m p*f (y p)*Real.exp (-y p))) :
    S.Comparison (fun p => fourWeightTarget (m p) (x p) (y p)) := by sorry
