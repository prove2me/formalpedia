-- Prove2me | Theorems.hex_0d.hex_59.Thm_GlobalTheory_TorsionForm_OneVec_HeatPull_tendstoLocallyUniformly_finsetSum
-- name    : GlobalTheory.TorsionForm.OneVec.HeatPull.tendstoLocallyUniformly_finsetSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:30.409203+00:00
-- url     : https://prove2.me/theorems/0d59735c-bb3a-4776-a852-d1ab826cb4f9
-- title:
--   Heat Pull: tendsto Locally Uniformly finset Sum
-- statement:
--   The Heat Pull construction uses the tendsto Locally Uniformly finset Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPull.lean#L56-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatKernelFundamentalDomainPull.lean#L56-L68

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureSumOfSectionsStatement
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVectorStatement
import Definitions.hex_77.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLambdaPullRhoIdentityStatement
import Definitions.hex_62.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPeriodicFundamentalDomainStatement
import Definitions.hex_1a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatKernelFundamentalDomainPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open GlobalTheory.TorsionForm.OneVec.HeatPull

theorem GlobalTheory.TorsionForm.OneVec.HeatPull.tendstoLocallyUniformly_finsetSum {ι X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] {l : Filter ℝ} (s : Finset ι) (F : ι → ℝ → X → V) (f : ι → X → V)
    (hF : ∀ i ∈ s, TendstoLocallyUniformly (F i) (f i) l) :
    TendstoLocallyUniformly (fun t z => ∑ i ∈ s, F i t z) (fun z => ∑ i ∈ s, f i z) l := by sorry
