-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.residue_field_card_le_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:31:24.213384+00:00
-- url     : https://prove2.me/submissions/929773c2-c840-4a03-9d4f-deb63043ee30

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_68.hex_21.Thm_CrystallineSemistableComparison_Pb_G3_padicIntegers_to_integers_coe
import Theorems.hex_b7.hex_29.Thm_CrystallineSemistableComparison_Pb_G3_residue_padicIntegers_to_integers
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] (s : Finset r.k)
    (hs : letI := ZMod.algebra r.k l; LinearIndependent (ZMod l) (fun i : s => (i : r.k))) :
    s.card ≤ Module.finrank ℚ_[l] K := by
  classical
  let _ := ZMod.algebra r.k l
  let y : s → OK l K := fun i => (r.surj i).choose
  have hy : ∀ i, r.ρ (y i) = i := fun i => (r.surj i).choose_spec
  have hli : LinearIndependent ℚ_[l] (fun i : s => ((y i : OK l K) : K)) := by
    rw [linearIndependent_iff']
    intro t g hg i0 hi0
    by_contra hne
    obtain ⟨j, hj, hmax⟩ := t.exists_max_image (fun i => ‖g i‖) ⟨i0, hi0⟩
    have hgj : g j ≠ 0 := by
      intro h0
      apply hne
      have := hmax i0 hi0
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    have hle : ∀ i ∈ t, ‖g i / g j‖ ≤ 1 := fun i hi => by
      rw [norm_div]
      exact div_le_one_of_le₀ (hmax i hi) (norm_nonneg _)
    let hZ : s → ℤ_[l] := fun i => if hi : i ∈ t then ⟨g i / g j, hle i hi⟩ else 0
    have hZv : ∀ i ∈ t, ((hZ i : ℤ_[l]) : ℚ_[l]) = g i / g j := fun i hi => by simp [hZ, hi]
    have hsumK : ∑ i ∈ t, ((padicIntegers_to_integers (K := K) (hZ i) * y i : OK l K) : K) = 0 := by
      have e : ∀ i ∈ t, ((padicIntegers_to_integers (K := K) (hZ i) * y i : OK l K) : K) = (g j)⁻¹ • (g i • ((y i : OK l K) : K)) := by
        intro i hi
        rw [Subring.coe_mul, padicIntegers_to_integers_coe, hZv i hi, smul_smul, Algebra.smul_def, div_eq_inv_mul]
      rw [Finset.sum_congr rfl e, ← Finset.smul_sum, hg, smul_zero]
    have hsum : ∑ i ∈ t, padicIntegers_to_integers (K := K) (hZ i) * y i = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, hsumK]
      rfl
    have hk : ∑ i ∈ t, PadicInt.toZMod (hZ i) • (i : r.k) = 0 := by
      have := congrArg r.ρ hsum
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hy, residue_padicIntegers_to_integers, Algebra.smul_def]
    have h0 := (linearIndependent_iff'.1 hs) t _ hk j hj
    have h1 : hZ j = 1 := by
      apply Subtype.ext
      rw [hZv j hj, div_self hgj]
      rfl
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  have := hli.fintype_card_le_finrank
  simpa using this
end CrystallineSemistableComparison.Pb.G3
