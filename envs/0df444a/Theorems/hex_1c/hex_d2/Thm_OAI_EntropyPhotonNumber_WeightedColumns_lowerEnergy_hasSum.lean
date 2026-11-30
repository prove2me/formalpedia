-- Prove2me | Theorems.hex_1c.hex_d2.Thm_OAI_EntropyPhotonNumber_WeightedColumns_lowerEnergy_hasSum
-- name    : OAI.EntropyPhotonNumber.WeightedColumns.lowerEnergy_hasSum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:55:07.991283+00:00
-- url     : https://prove2.me/theorems/1cd24f5d-79bd-48d3-a54e-48a6ba7c2022
-- title:
--   Lower ladder energy of weighted columns equals the mean occupation of the mode
-- statement:
--   Let $F=\ell^2(\mathbb{N}^n,\mathbb{C})$ be the $n$-mode Fock space with annihilation operators $a_j$, number operators $\hat n_j=a_j^\dagger a_j$ and the weight $\hat N=1+\sum_j\hat n_j$ (diagonal, $\hat N|k\rangle=(1+|k|)|k\rangle$); states are positive operators on $F$ with number-basis diagonal summing to $1$. A *weighted column family* of a state $\mu$ is a family $(x_l)$ in $F$ with $\sum_l\|x_l\|^2<\infty$ such that $y_l=\hat N^{-3}x_l$ satisfy $\sum_l\|y_l\|^2=1$ and $\sum_l|y_l\rangle\langle y_l|=\mu$.
--
--   For a weighted column family $x$ of a state $\rho$ and a mode $j$ define the *lower energy*
--   $$\mathcal E_j(x)=\sum_l\bigl\|a_j\,\hat N^{-3}x_l\bigr\|^2=\sum_l\|a_jy_l\|^2 .$$
--
--   **Theorem.** For every state $\rho$, every weighted column family $x$ of $\rho$ and every mode $j$, the series $\sum_{k\in\mathbb{N}^n}k_j\,\langle k|\rho|k\rangle$ converges and
--   $$\sum_{k\in\mathbb{N}^n}k_j\,\langle k|\rho|k\rangle=\mathcal E_j(x).$$
--
--   So the lower energy does not depend on the chosen column family: it is the mean photon number $\operatorname{Tr}\rho\,\hat n_j$ of mode $j$, which in particular is finite whenever $\rho$ admits weighted columns.
--
--   **Formalization Note** The conclusion is a `HasSum` statement for the real parts of the diagonal entries `entry ρ.op k k`; $\mathcal E_j(x)$ is `X.lowerEnergy j`, a `tsum` of `‖sandwich 0 3 j (X.vector l)‖^2`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/PhotonNumber/Minimum.lean#L520-L542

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
import Definitions.hex_fa.hex_02.Def_OAI_InformationTheory_PhotonNumber_Minimum

open OAI OAI.EntropyPhotonNumber OAI.EntropyPhotonNumber.WeightedColumns
open scoped BigOperators ComplexConjugate
open scoped BigOperators
open MvPolynomial
open scoped BigOperators ComplexConjugate Classical
open Submodule
open scoped ENNReal
open scoped ComplexConjugate
open ContinuousLinearMap
open Set Filter Topology Metric
open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped ENNReal NNReal
open Filter Topology
open Set Filter Topology MeasureTheory
open QuantumTrace Annihilation
variable {n : ℕ} {ρ : State n}

theorem OAI.EntropyPhotonNumber.WeightedColumns.lowerEnergy_hasSum (X : WeightedColumns ρ) (j : Fin n) :
    HasSum (fun k => (k j:ℝ)*(entry ρ.op k k).re) (X.lowerEnergy j) := by sorry
