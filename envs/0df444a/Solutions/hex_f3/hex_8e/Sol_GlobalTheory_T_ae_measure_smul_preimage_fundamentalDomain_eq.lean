-- Prove2me | solution 1 for GlobalTheory.T.ae_measure_smul_preimage_fundamentalDomain_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:20:05.429202+00:00
-- url     : https://prove2.me/submissions/8b9c15dc-2c87-47ae-82ad-80da7b0a6209

import Mathlib
import Definitions.hex_2f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSmulPreimageFundamentalDomainEq
import Mathlib
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_b1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSmulPreimageFundamentalDomainEqStatement
import Theorems.hex_10.hex_cc.Thm_GlobalTheory_CovolIndep_ae_measure_slice_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S X : Type) [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X] [MeasurableSMul₂ S X] [MeasurableMul₂ S] [MeasurableInv S] (ν : Measure S) [SFinite ν] [ν.IsMulLeftInvariant] (μ : Measure X) [SFinite μ] [SMulInvariantMeasure S X μ] (Γ : Subgroup S) [Countable Γ] (D : Set X), MeasurableSet D → IsFundamentalDomain Γ D μ → ∀ (E : Set S), IsFundamentalDomain Γ E ν → ∀ᵐ y ∂μ, ν {s | s • y ∈ D} = ν E := by
  first | exact @GlobalTheory.CovolIndep.ae_measure_slice_eq | exact GlobalTheory.CovolIndep.ae_measure_slice_eq | (intros; apply GlobalTheory.CovolIndep.ae_measure_slice_eq <;> assumption)
end _root_.GlobalTheory.T
