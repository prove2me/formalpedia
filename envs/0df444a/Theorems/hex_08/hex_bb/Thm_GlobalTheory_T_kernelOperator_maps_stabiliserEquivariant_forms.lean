-- Prove2me | Theorems.hex_08.hex_bb.Thm_GlobalTheory_T_kernelOperator_maps_stabiliserEquivariant_forms
-- name    : GlobalTheory.T.kernelOperator_maps_stabiliserEquivariant_forms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:41:14.529331+00:00
-- url     : https://prove2.me/theorems/08bb7a0c-f6cc-538e-bc67-21377404d32b
-- title:
--   T: kernel Operator maps stabiliser Equivariant forms
-- statement:
--   The T construction uses the kernel Operator maps stabiliser Equivariant forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelOperatorMapsStabiliserEquivariantFormsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelOperatorMapsStabiliserEquivariantFormsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelOperatorMapsStabiliserEquivariantForms
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_05.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsAre
import Definitions.hex_6d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelOperatorMapsStabiliserEquivariantFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms Formalism.L2.Col Formalism.L2.DIV Formalism.HermitianLatticesTheory GlobalTheory.KerJ NumberField IsDedekindDomain Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelOperator_maps_stabiliserEquivariant_forms : ∀ (D : D7) (u : D.what₂.Word) (C : ColumnChain D.R D.what₂.Tau (D.hcW u)) (A : ColumnsAtT D.R C) (Pm : PeriodMap D.R C) (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A Pm) (O : GL3Theta.LiftObj D C) (G : StabDat C), FormsAre M O G → (∀ i < D.R.m, UnfIs O i (nuT D u i)) → (∀ i < D.R.m, ∀ c c', Differentiable ℂ (O.Th i c c')) → (∀ i < D.R.m, ∀ c c', ∀ g ∈ G (i + 1) c', TermLaw O i c c' g) → ∀ i < D.R.m, ∀ φ ∈ M.Fi i, C.K i φ ∈ M.Fi (i + 1) := by sorry
