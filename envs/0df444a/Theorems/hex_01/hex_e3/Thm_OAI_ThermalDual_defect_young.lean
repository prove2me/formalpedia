-- Prove2me | Theorems.hex_01.hex_e3.Thm_OAI_ThermalDual_defect_young
-- name    : OAI.ThermalDual.defect_young
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:47:51.45013+00:00
-- url     : https://prove2.me/theorems/01e3eaff-e504-4c01-a680-7c5b690f5ddd
-- title:
--   A Young-type absorption inequality for a perturbed defect bound
-- statement:
--   Let $x,a,m,C,\kappa,\varepsilon$ be real numbers with $x\ge0$, $a\ge0$, $m\ge0$, $C>0$, $\kappa\ge0$, $\varepsilon>0$, and suppose
--   $$\kappa\le\frac{\varepsilon^2}{4(\varepsilon+2)C^2}\qquad\text{and}\qquad x\le a+\sqrt{2\kappa}\,C\,m .$$
--   Then
--   $$x^2\le a^2+\frac\varepsilon2\bigl(a^2+m^2\bigr).$$
--
--   So a bound $x\le a+(\text{small})\cdot m$ with a perturbation coefficient $\sqrt{2\kappa}C$ that is small relative to $\varepsilon$ yields a squared bound with only an $\varepsilon/2$ relative loss. It is used to absorb the output-replacement error term, of size $\sqrt{2\kappa}$, into an arbitrarily small multiplicative slack.
--
--   **Formalization Note** The hypotheses $a\ge0$ and $m\ge0$ appear in the Lean statement (as unused named hypotheses); the argument needs only $x\ge0$, $C>0$, $\kappa\ge0$, $\varepsilon>0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/PhotonNumber/Duality.lean#L374-L393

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
import Definitions.hex_53.hex_08.Def_OAI_InformationTheory_PhotonNumber_PhysicalMinimum
import Definitions.hex_eb.hex_57.Def_OAI_InformationTheory_PhotonNumber_Duality

open OAI
open scoped BigOperators ComplexConjugate
open scoped BigOperators
open MvPolynomial
open scoped BigOperators ComplexConjugate Classical
open Submodule
open scoped ENNReal
open scoped ComplexConjugate
open ContinuousLinearMap
open Set Filter Topology Complex Metric
open MeasureTheory Set Filter Topology Complex Metric InnerProductSpace
open scoped ENNReal NNReal
open Filter Topology
open Set Filter Topology Complex MeasureTheory
variable {I J : Type*} [Fintype I] [Fintype J]

theorem OAI.ThermalDual.defect_young {x a m C κ ε : ℝ}
    (hx : 0 ≤ x) (_ha : 0 ≤ a) (_hm : 0 ≤ m) (hC : 0 < C) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hk : κ ≤ ε^2/(4*(ε+2)*C^2))
    (ht : x ≤ a+Real.sqrt (2*κ)*C*m) :
    x^2 ≤ a^2+ε/2*(a^2+m^2) := by sorry
