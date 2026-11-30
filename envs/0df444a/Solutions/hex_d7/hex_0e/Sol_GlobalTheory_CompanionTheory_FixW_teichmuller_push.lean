-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.teichmuller_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:58:10.19613+00:00
-- url     : https://prove2.me/submissions/2f2b8c80-9c8a-4d7b-981f-44942828344d

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
import Theorems.hex_b4.hex_d8.Thm_GlobalTheory_CompanionTheory_FixW_sum_teichmuller
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
local notation "τ" => WittVector.teichmuller l
namespace GlobalTheory.CompanionTheory.FixW
theorem _root_.solution {I J : Type} [Fintype I] [DecidableEq J] {e : I → A.A}
    (he : CompleteOrthogonalIdempotents e) (v : I → J) (c : J) :
    τ (∑ i with v i = c, e i) = ∑ i with v i = c, τ (e i) := by
  calc τ (∑ i with v i = c, e i) = τ (∑ i with v i = c, e i) * ∑ i, τ (e i) := by
        rw [sum_teichmuller A he, mul_one]
    _ = ∑ i, τ ((∑ j with v j = c, e j) * e i) := by
        rw [Finset.mul_sum]
        simp only [map_mul]
    _ = ∑ i, if v i = c then τ (e i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm]
        split_ifs with h
        · rw [he.1.mul_sum_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
        · rw [he.1.mul_sum_of_notMem (fun hi => h (Finset.mem_filter.1 hi).2),
            WittVector.teichmuller_zero]
    _ = ∑ i with v i = c, τ (e i) := (Finset.sum_filter _ _).symm
end GlobalTheory.CompanionTheory.FixW
