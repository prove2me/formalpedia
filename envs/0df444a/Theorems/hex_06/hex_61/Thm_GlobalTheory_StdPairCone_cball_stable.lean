-- Prove2me | Theorems.hex_06.hex_61.Thm_GlobalTheory_StdPairCone_cball_stable
-- name    : GlobalTheory.StdPairCone.cball_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:04.695485+00:00
-- url     : https://prove2.me/theorems/0661990b-c425-5506-b89e-8446baf41bbf
-- title:
--   Std Pair Cone: cball stable
-- statement:
--   The Std Pair Cone construction uses the cball stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantOfClose.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantOfClose.lean#L36-L43

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_fd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantOfClose
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] measFvStd
attribute [local instance] borelFvStd
noncomputable section
open GlobalTheory GlobalTheory.StdPairCone
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.StdPairCone.cball_stable {c : ℕ} {ϖ : kˣ} (hϖ : GlobalTheory.SplitFlip.IsUnif ϖ) {x y : k}
    (hxy : valuation k (y - x) ≤ valuation k ((ϖ ^ (c + 1) : kˣ) : k)) (hx : x ∈ GlobalTheory.SplitWeil.cball (ϖ ^ c)) :
    y ∈ GlobalTheory.SplitWeil.cball (ϖ ^ c) := by sorry
