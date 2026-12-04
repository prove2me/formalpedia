-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstChernComparison.isLog_dlog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:29:22.733629+00:00
-- url     : https://prove2.me/submissions/8b0e75d0-de71-4f7b-a84e-835990036925

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_09.hex_1e.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_dxi_mem
import Theorems.hex_2e.hex_b1.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_dd_dxi
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_0d.hex_6c.Thm_GroundTheory_PAdicHodge_ACris_dpow_mul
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
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FirstChernComparison
theorem _root_.solution (k : Bool) (A : PAlg l) (n : ℕ) (u : A.A) (hu : A.sharp u = 1) (v : A.Acr n)
    (hv : v = A.toAcr n (WittVector.teichmuller l u)) :
    E.IsLog A n (WittVector.teichmuller l u) (dlog (DD k A n) (l * n) v) := by
  have h1 : WittVector.teichmuller l u - 1 ∈ Ideal.span {A.xi} := by
    have h0 : A.th (WittVector.teichmuller l u - 1) = 0 := by
      rw [map_sub, map_one]; exact sub_eq_zero.2 hu
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  refine ⟨fun m => algebraMap A.W A.Acr0 c ^ m * A.dxi0 m, fun m => ?_, ?_⟩
  · rw [← hc]
    change algebraMap A.W (Localization.Away (l : A.W)) c ^ m * dpw m A.xi = dpw m (c * A.xi)
    simp only [dpw, map_mul, mul_pow]; ring
  · have hd : v - 1 = A.toAcr n c * A.dxi n 1 := by
      rw [hv, ← toAcr_xi, ← map_mul, hc, map_sub, map_one]
    simp only [dlog, hd]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [DividedPowers.dpow_mul _ (dxi_mem k A n), dd_dxi, map_mul, map_pow]
    rfl
end GlobalTheory.CompanionTheory.FirstChernComparison
