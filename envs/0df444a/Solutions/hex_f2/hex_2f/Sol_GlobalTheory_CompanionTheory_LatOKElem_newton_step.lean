-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.newton_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:08.898095+00:00
-- url     : https://prove2.me/submissions/de4e66b0-ea78-4635-801b-d5ab0c727bba

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (E : R[X]) (a T y v e : R) (hv : E.derivative.eval a * v = T)
    (hE : E.eval a = T ^ 2 * y * e) (n : ℕ) :
    ∃ z r : R, E.eval (a + T * y * z) = T ^ 2 * y ^ (n + 1) * r := by
  induction n with
  | zero => exact ⟨0, e, by simp [hE]⟩
  | succ n ih =>
    obtain ⟨z, r, h⟩ := ih
    obtain ⟨z', hz'⟩ := Polynomial.evalSubFactor E.derivative (a + T * y * z) a
    set h' := -(T * v * y ^ (n + 1) * r) with hh'
    obtain ⟨k, hk⟩ := Polynomial.binomExpansion E (a + T * y * z) h'
    refine ⟨z - v * y ^ n * r, -(z' * z * v * r) + k * v ^ 2 * y ^ n * r ^ 2, ?_⟩
    have e1 : a + T * y * (z - v * y ^ n * r) = a + T * y * z + h' := by rw [hh']; ring
    have e2 : E.derivative.eval (a + T * y * z) = E.derivative.eval a + z' * (T * y * z) := by
      linear_combination hz'
    rw [e1, hk, h, e2, hh']
    linear_combination (-(T * y ^ (n + 1) * r)) * hv
end GlobalTheory.CompanionTheory.LatOKElem
