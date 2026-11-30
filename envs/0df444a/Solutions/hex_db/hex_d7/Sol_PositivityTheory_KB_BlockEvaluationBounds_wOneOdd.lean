-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.wOneOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:01:19.847137+00:00
-- url     : https://prove2.me/submissions/ab9d75a9-9998-4e49-9f75-c7896b09a504

import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights
import Theorems.hex_32.hex_e5.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_tmC_relabel
import Theorems.hex_b4.hex_63.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_tmC_inv_star
import Theorems.hex_4a.hex_41.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_rot_rev
import Theorems.hex_4d.hex_56.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_alt_relabel
import Theorems.hex_6c.hex_64.Thm_P2M_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_alt_zero__8b02a10a1d11
import Theorems.hex_31.hex_5a.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_const_of_cycle
import Theorems.hex_2f.hex_df.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_sameCycle_of_ncyc
import Theorems.hex_28.hex_09.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_conj_rot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants BlockInvariants.AlternatingWeights
open AlternatingWeights
namespace PositivityTheory.KB.BlockEvaluationBounds
theorem _root_.solution : WOneOdd := by
  intro L _ _ N q x hodd hx
  obtain ⟨σ, w, ε⟩ := x
  have hq : 0 < q := hodd.pos
  have hx' : ncyc σ = 1 := hx
  by_cases hw : ∀ i, w (σ i) = w i
  · obtain ⟨w0, rfl⟩ : ∃ w0, w = fun _ => w0 :=
      ⟨w ⟨0, hq⟩, funext fun i => const_of_cycle σ w hw i ⟨0, hq⟩ (sameCycle_of_ncyc σ hx' i ⟨0, hq⟩)⟩
    obtain ⟨c, rfl⟩ := conj_rot σ hx'
    have hrel : AT (N := N) ((c⁻¹ * finRotate q * c, fun _ => w0, ε) : Pat L q) =
        ((Equiv.Perm.sign c⁻¹ : ℤ) : ℝ) • AT (N := N) ((finRotate q, fun _ => w0, ε) : Pat L q) := by
      simp only [AT]
      apply alt_relabel
      intro v
      simp only [tmR, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, tmC_relabel]
    have hrev : ∀ Y : Fin q → HS L N, tmC (finRotate q) (fun _ => w0) (Y ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin q))⁻¹)
        = star (tmC (finRotate q) (fun _ => w0) Y) := by
      intro Y
      rw [← tmC_relabel, rot_rev, tmC_inv_star]
    have hrev' : ∀ Y : Fin q → HS L N, tmC (finRotate q) (fun _ => w0) (Y ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin q)))
        = star (tmC (finRotate q) (fun _ => w0) Y) := by
      intro Y
      simpa using hrev Y
    have hvan : AT (N := N) ((finRotate q, fun _ => w0, true) : Pat L q) = 0 ∨
        AT (N := N) ((finRotate q, fun _ => w0, false) : Pat L q) = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign ((Fin.revPerm : Equiv.Perm (Fin q))⁻¹)) with hs | hs
      · left
        simp only [AT]
        apply alt_zero' _ ((Fin.revPerm : Equiv.Perm (Fin q))⁻¹) _ hs
        intro v
        simp [tmR, hrev']
      · right
        have h2 := alt_relabel (tmR (N := N) (finRotate q) (fun _ => w0) false)
          (tmR (finRotate q) (fun _ => w0) false) ((Fin.revPerm : Equiv.Perm (Fin q))⁻¹)
          (fun v => by simp [tmR, hrev'])
        rw [hs] at h2
        simp only [AT]
        ext v
        have h3 := congrArg (fun F => F v) h2
        simp at h3
        simp
        linarith
    rcases hvan with h0 | h0 <;> cases ε
    · exact ⟨((Equiv.Perm.sign c⁻¹ : ℤ) : ℝ), w0, by rw [hrel, h0, add_zero]⟩
    · exact ⟨0, w0, by rw [hrel, h0, smul_zero, zero_smul]⟩
    · exact ⟨0, w0, by rw [hrel, h0, smul_zero, zero_smul]⟩
    · exact ⟨((Equiv.Perm.sign c⁻¹ : ℤ) : ℝ), w0, by rw [hrel, h0, zero_add]⟩
  · refine ⟨0, w ⟨0, hq⟩, ?_⟩
    rw [zero_smul]
    have h0 : tmR (N := N) σ w ε = 0 := by
      ext v
      simp only [tmR, tmC, if_neg hw, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousMultilinearMap.zero_apply, map_zero]
    simp only [AT]
    rw [h0, map_zero]
end PositivityTheory.KB.BlockEvaluationBounds
