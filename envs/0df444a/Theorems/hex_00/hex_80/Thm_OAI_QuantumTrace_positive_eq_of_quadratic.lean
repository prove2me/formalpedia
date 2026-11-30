-- Prove2me | Theorems.hex_00.hex_80.Thm_OAI_QuantumTrace_positive_eq_of_quadratic
-- name    : OAI.QuantumTrace.positive_eq_of_quadratic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:42:17.338661+00:00
-- url     : https://prove2.me/theorems/008086e0-5ed4-4e60-85d9-b629713f3ab9
-- title:
--   Positive operators with equal real quadratic forms are equal
-- statement:
--   Let $E$ be a complex inner product space and let $A,B$ be bounded linear operators on $E$ that are positive, i.e. self-adjoint with $\langle x,Ax\rangle\ge0$ and $\langle x,Bx\rangle\ge0$ for all $x$. If
--   $$\operatorname{Re}\langle x,Ax\rangle=\operatorname{Re}\langle x,Bx\rangle\qquad\text{for all }x\in E,$$
--   then $A=B$.
--
--   This lets one identify a positive operator from its quadratic form alone, which is how operators defined by (possibly infinite) weighted sums of squares are matched with explicitly constructed positive operators.
--
--   **Formalization Note** Positivity is Mathlib's `ContinuousLinearMap.IsPositive`; completeness of $E$ is not assumed.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/PhotonNumber/FiniteVariation.lean#L2783-L2796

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
import Definitions.hex_79.hex_14.Def_OAI_InformationTheory_PhotonNumber_SpectralForms
import Definitions.hex_78.hex_be.Def_OAI_InformationTheory_PhotonNumber_Contraction
import Definitions.hex_96.hex_4d.Def_OAI_InformationTheory_PhotonNumber_FiniteVariation

open OAI OAI.QuantumTrace
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate
open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped BigOperators
open MvPolynomial
open scoped BigOperators ComplexConjugate Classical
open Submodule
open scoped ENNReal
open Module
open scoped ComplexConjugate BigOperators Matrix
open NormedSpace
open scoped Matrix.Norms.Operator
open scoped Topology
open MeasureTheory NormedSpace
open Filter Asymptotics Topology
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem OAI.QuantumTrace.positive_eq_of_quadratic {A B : E →L[ℂ] E} (hA : A.IsPositive) (hB : B.IsPositive)
    (h : ∀ x, (inner ℂ x (A x)).re=(inner ℂ x (B x)).re) : A=B := by sorry
