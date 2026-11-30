-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.kappa_bound_of_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:32:17.464527+00:00
-- url     : https://prove2.me/submissions/b629b8f6-e62c-44bd-b87f-7dac170aa03e

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Theorems.hex_ee.hex_98.Thm_Formalism_MainNotions_N_Ln17_kappa_bound_window_sum
import Theorems.hex_62.hex_2d.Thm_Formalism_MainNotions_N_Ln17_letter_size_add_le_height
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution {n : ℕ} [NeZero n] (l : ℕ) (hl : 11 ≤ l) (b w S η : ℕ) (up : ZMod n → Bool)
    (size : ZMod n → ℕ) (h20w : 20 * w ≤ b)
    (hnt : ∀ i, ¬ Formalism.MainNotions.TruncatedSeriesCountingBounds.Thick b η size i → size i ≤ w) (hsz : ∀ i, η < size i) (c : ZMod n) :
    ((arcOf b w S η up size).len c ≤ 3 → (kapC l (arcOf b w S η up size) c : ℝ) ≤
      13 * S + 3 * Real.logb l (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)) + 3) ∧
    (∀ R : ℕ, 1 ≤ R → (arcOf b w S η up size).len c ≤ R → (kapC l (arcOf b w S η up size) c : ℝ) ≤
      3 * (R : ℝ) ^ 2 * ((S : ℝ) + 1 + Real.logb l (2 * (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℝ)))) := by
  let a : Fin ((arcOf b w S η up size).len c) → ℤ := fun k =>
    if up (c - ((k : ℕ) : ZMod n)) then -((size (c - ((k : ℕ) : ZMod n)) : ℕ) : ℤ) - S
    else ((size (c - ((k : ℕ) : ZMod n)) : ℕ) : ℤ)
  have hwin : ∀ k, ∀ i ∈ Finset.Ico (a k) (a k + S),
      i ≠ 0 ∧ |i| ≤ ((Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size : ℕ) : ℤ) := by
    intro k i hi
    have h1 := letter_size_add_le_height b w S η size h20w hnt (c - ((k : ℕ) : ZMod n))
    have h2 := hsz (c - ((k : ℕ) : ZMod n))
    simp only [Finset.mem_Ico, a] at hi
    split_ifs at hi <;> exact ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩
  have hty : ∀ x, (arcOf b w S η up size).ty x =
      if up x then Formalism.MainNotions.LocalTheoryWindows.LT.up (size x) else Formalism.MainNotions.LocalTheoryWindows.LT.down (size x) := fun _ => rfl
  have hSS : (arcOf b w S η up size).S = S := rfl
  have hJS : (arcOf b w S η up size).JS c ⊆ Finset.univ.biUnion fun k => Finset.Ico (a k) (a k + S) := by
    intro i hi
    simp only [Formalism.MainNotions.ArcLiftingSetup.ArcP.JS, Finset.mem_union] at hi
    rcases hi with hi | hi
    · rw [if_neg] at hi
      · simp at hi
      rintro ⟨s, -, hs⟩
      rw [hty] at hs
      split_ifs at hs
    · rw [Finset.mem_biUnion] at hi
      obtain ⟨s, hs, hi⟩ := hi
      rw [Finset.mem_range] at hs
      rw [Finset.mem_biUnion]
      refine ⟨⟨s, hs⟩, Finset.mem_univ _, ?_⟩
      rw [hty, hSS] at hi
      by_cases hu : up (c - (s : ZMod n)) <;> simp [a, hu] at hi ⊢ <;> omega
  exact kappa_bound_window_sum l hl ((arcOf b w S η up size).len c) S (Formalism.MainNotions.TruncatedSeriesCountingBounds.hB b w S η size) a hwin
    ((arcOf b w S η up size).JS c) hJS
end Formalism.MainNotions.N.Ln17
