-- Prove2me | Theorems.hex_20.hex_bd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceKernelDecomposition_isCcInf_indicator
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition.isCcInf_indicator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:08:13.538725+00:00
-- url     : https://prove2.me/theorems/20bd729d-6934-566c-9ad5-fc62ad647147
-- title:
--   Trace Kernel Decomposition: is Cc Inf indicator
-- statement:
--   The Trace Kernel Decomposition construction uses the is Cc Inf indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TraceKernelDecomposition.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/TraceKernelDecomposition.lean#L83-L99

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition.isCcInf_indicator (θ : InfF D) (V : HSp D) {K : Subgroup (GA D V)} (ho : IsOpen (K : Set (GA D V)))
    (hc : IsCompact (K : Set (GA D V))) (hK : GinfC V ≤ K) :
    IsCcInf θ V ((K : Set (GA D V)).indicator fun _ => 1) := by sorry
