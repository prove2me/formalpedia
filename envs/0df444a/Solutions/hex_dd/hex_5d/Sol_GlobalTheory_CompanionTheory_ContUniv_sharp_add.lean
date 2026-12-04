-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.sharp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:13:27.436201+00:00
-- url     : https://prove2.me/submissions/ada5d42f-d1c8-41c4-bc43-e2634afd2bde

import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_3d.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantToZModPow
import Definitions.hex_6b.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulSubEqZeroOfSum
import Theorems.hex_2a.hex_2d.Thm_GlobalTheory_CompanionTheory_ContUniv_sharp_zero
import Theorems.hex_14.hex_35.Thm_CrystallineSemistableComparison_RL_sharp_cong
import Theorems.hex_61.hex_cc.Thm_GlobalTheory_CompanionTheory_RootsLC_sharp_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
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
theorem _root_.solution (A : PAlg l) {e f : A.A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : e * f = 0) : A.sharp (e + f) = A.sharp e + A.sharp f := by
  have hs : IsIdempotentElem (e + f) := by
    have h' : f * e = 0 := by rw [mul_comm, h]
    simp only [IsIdempotentElem, add_mul, mul_add, h, h', he.eq, hf.eq, add_zero, zero_add]
  have h1 := (RL.sharp_cong A).2.2 _ hs
  have h2 := (RL.sharp_cong A).2.2 _ he
  have h3 := (RL.sharp_cong A).2.2 _ hf
  have h4 : (1 - (e + f)) = (1 - e) * (1 - f) := by
    have : (1 - e) * (1 - f) = 1 - e - f + e * f := by ring
    rw [this, h]; ring
  have h5 : A.sharp e * A.sharp f = 0 := by rw [← map_mul, h, sharp_zero]
  rw [h4, map_mul, h2, h3] at h1
  have : (1 - A.sharp e) * (1 - A.sharp f) = 1 - A.sharp e - A.sharp f + A.sharp e * A.sharp f := by ring
  rw [this, h5] at h1
  have h6 : A.sharp (e + f) = 1 - (1 - A.sharp e - A.sharp f + 0) := by rw [h1]; ring
  rw [h6]; ring
end GlobalTheory.CompanionTheory.ContUniv
