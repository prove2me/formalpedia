-- Prove2me | Theorems.hex_2c.hex_07.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceKernelDecomposition_exists_isCcInf
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition.exists_isCcInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:08:20.379383+00:00
-- url     : https://prove2.me/theorems/2c071ae6-a611-56d2-be82-b5d5fd819000
-- title:
--   Trace Kernel Decomposition: exists is Cc Inf
-- statement:
--   The Trace Kernel Decomposition construction uses the exists is Cc Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TraceKernelDecomposition.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TraceKernelDecomposition.lean#L101-L111

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.Mem.Th
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition.exists_isCcInf (θ : InfF D) (V : HSp D) (hV : V.gram = 1) : ∃ f, IsCcInf θ V f ∧ f 1 = 1 := by sorry
