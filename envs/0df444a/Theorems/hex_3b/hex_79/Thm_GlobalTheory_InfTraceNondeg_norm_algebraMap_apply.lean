-- Prove2me | Theorems.hex_3b.hex_79.Thm_GlobalTheory_InfTraceNondeg_norm_algebraMap_apply
-- name    : GlobalTheory.InfTraceNondeg.norm_algebraMap_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:27.15031+00:00
-- url     : https://prove2.me/theorems/3b7911bd-620c-560f-bbeb-0f48714462ab
-- title:
--   Inf Trace Nondeg: norm algebra Map apply
-- statement:
--   The Inf Trace Nondeg construction uses the norm algebra Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealTraceArchimedeanEmbeddingsNondegenerate.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealTraceArchimedeanEmbeddingsNondegenerate.lean#L18-L20

import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
import Definitions.hex_a4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealTraceArchimedeanEmbeddingsNondegenerate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.InfTraceNondeg
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.InfTraceNondeg.norm_algebraMap_apply (x : K) (v : InfinitePlace K) :
    ‖(algebraMap K (InfiniteAdeleRing K) x) v‖ = v x := by sorry
