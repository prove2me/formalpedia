-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.sharp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:45:13.092139+00:00
-- url     : https://prove2.me/submissions/63035bab-e84c-416c-a38a-b5e0ff2e048d

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_zero
import Theorems.hex_dd.hex_5d.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_add
import Theorems.hex_61.hex_cc.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (A : PAlg l) {I : Type} (s : Finset I) (e : I → A.A)
    (hi : ∀ i ∈ s, IsIdempotentElem (e i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) :
    A.sharp (∑ i ∈ s, e i) = ∑ i ∈ s, A.sharp (e i) ∧ IsIdempotentElem (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using sharp_zero A, by simp [IsIdempotentElem]⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i h => hi i (Finset.mem_insert_of_mem h))
      (fun i h j h' => ho i (Finset.mem_insert_of_mem h) j (Finset.mem_insert_of_mem h'))
    have h3 : e a * ∑ i ∈ s, e i = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i h => ho a (Finset.mem_insert_self _ _) i
        (Finset.mem_insert_of_mem h) (fun e' => ha (e' ▸ h))
    have h4 := hi a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨by rw [sharp_add A h4 h2 h3, h1], ?_⟩
    have h5 : (∑ i ∈ s, e i) * e a = 0 := by rw [mul_comm, h3]
    simp only [IsIdempotentElem, add_mul, mul_add, h3, h5, h4.eq, h2.eq, add_zero, zero_add]
end GlobalTheory.CompanionTheory.ContUniv
