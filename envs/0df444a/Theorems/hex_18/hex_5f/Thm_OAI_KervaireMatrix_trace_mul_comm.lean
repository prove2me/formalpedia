-- Prove2me | Theorems.hex_18.hex_5f.Thm_OAI_KervaireMatrix_trace_mul_comm
-- name    : OAI.KervaireMatrix.trace_mul_comm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T17:58:45.538496+00:00
-- url     : https://prove2.me/theorems/185f53ba-6ede-4a3a-b4a1-e52f8e7e4ea1
-- title:
--   The matrix trace is tracial on equivariant operators
-- statement:
--   Let $A$ be a group, $\ell^2(D\times A)$ the direct sum of $|D|$ copies of $\ell^2(A)$ for a finite set $D$, and call an operator equivariant if it commutes with the diagonal right translations $\delta_{(i,x)}\mapsto\delta_{(i,xa^{-1})}$. The trace is $\mathrm{Tr}(T)=\sum_{i\in D}\langle\delta_{(i,1)},T\delta_{(i,1)}\rangle$. For equivariant operators $S,T$,
--   $$
--   \mathrm{Tr}(ST)=\mathrm{Tr}(TS).
--   $$
--
--   So $\mathrm{Tr}$ is a trace on matrices over the group von Neumann algebra of an arbitrary group.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/GroupTheory/Kervaire/MatrixTrace.lean#L111-L124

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

open OAI OAI.KervaireMatrix
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open KervaireRegular
variable {D A : Type*} [Group A]
variable [Fintype D]

theorem OAI.KervaireMatrix.trace_mul_comm {S T : Operator D A} (hS : InCommutant S) (hT : InCommutant T) :
    trace (S*T) = trace (T*S) := by sorry
