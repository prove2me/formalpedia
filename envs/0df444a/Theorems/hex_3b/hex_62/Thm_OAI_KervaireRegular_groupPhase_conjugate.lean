-- Prove2me | Theorems.hex_3b.hex_62.Thm_OAI_KervaireRegular_groupPhase_conjugate
-- name    : OAI.KervaireRegular.groupPhase_conjugate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T18:01:57.454631+00:00
-- url     : https://prove2.me/theorems/3b620c98-3578-4f68-bb10-944cacab7109
-- title:
--   Group phases are conjugation invariant
-- statement:
--   For a group $A$, a unit scalar $z$ and $a\in A$, the group phase is $\mathrm{gph}_z(a)=\mathrm{ph}_{\delta_1}(zL(a))$, the fractional phase at $\delta_1$ of the rotated left translation on $\ell^2(A)$. For all $a,b\in A$,
--   $$
--   \mathrm{gph}_z(bab^{-1})=\mathrm{gph}_z(a).
--   $$
--
--   So the group phase is a class function on $A$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Kervaire/WeightedCycles.lean#L161-L178

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles

open OAI OAI.KervaireRegular
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open KervaireSpectral
open scoped Classical
variable {A : Type*} [Group A]

theorem OAI.KervaireRegular.groupPhase_conjugate (z : ℂ) (hz : z ∈ unitary ℂ) (a b : A) :
    groupPhase z hz (b*a*b⁻¹) = groupPhase z hz a := by sorry
