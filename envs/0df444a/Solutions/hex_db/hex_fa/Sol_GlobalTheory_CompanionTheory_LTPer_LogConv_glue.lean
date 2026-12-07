-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogConv.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:07:24.726349+00:00
-- url     : https://prove2.me/submissions/f75e9783-df76-4578-a3df-75378d639ec2

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTends
import Theorems.hex_bd.hex_38.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_sub
import Theorems.hex_f5.hex_5d.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_mul
import Theorems.hex_68.hex_c4.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_of_mem
import Theorems.hex_2c.hex_c9.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_anti
import Theorems.hex_c1.hex_3e.Thm_GlobalTheory_CompanionTheory_LTPer_LogConv_near_all
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogConv
variable {B : Type} [CommRing B] {S : Subring B} {ϖ : B} {J : Ideal B}
variable {F : ℕ → Ideal B}
namespace GlobalTheory.CompanionTheory.LTPer.LogConv
theorem _root_.solution (E : PerEnv S F ϖ) {ϖ' : B} (hu : ϖ * ϖ' = 1) (x : ℕ → B)
    (h : ∀ k, ∃ (c : ℕ) (t : B), ∀ m, ∃ N, ∀ n ≥ N, Near S ϖ (F k) m (ϖ ^ c * (x n - t))) :
    ∃ t, Tends S F ϖ x t := by
  choose c t h using h
  have key : ∀ k, t (k + 1) - t k ∈ F k := fun k => by
    have hall : ∀ m, Near S ϖ (F k) m (ϖ ^ (c k + c (k + 1)) * (t (k + 1) - t k)) := fun m => by
      obtain ⟨N1, h1⟩ := h k m
      obtain ⟨N2, h2⟩ := h (k + 1) m
      have a1 := h1 (max N1 N2) (le_max_left _ _)
      have a2 := near_anti (E.anti k) (h2 (max N1 N2) (le_max_right _ _))
      have b1 := near_mul (near_of_mem (S.pow_mem E.mem (c (k + 1)))) a1
      have b2 := near_mul (near_of_mem (S.pow_mem E.mem (c k))) a2
      have b := near_sub b1 b2
      rw [zero_add] at b
      convert b using 1; ring
    have := (F k).mul_mem_left (ϖ' ^ (c k + c (k + 1))) (near_all E k hall)
    convert this using 1
    rw [← mul_assoc, ← mul_pow, mul_comm ϖ', hu, one_pow, one_mul]
  obtain ⟨T, hT⟩ := E.complete t key
  refine ⟨T, fun k => ⟨c k, fun m => ?_⟩⟩
  obtain ⟨N, hN⟩ := h k m
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨s, hs, hf⟩ := hN n hn
  refine ⟨s, hs, ?_⟩
  have := (F k).sub_mem hf ((F k).mul_mem_left (ϖ ^ c k) (hT k))
  convert this using 1; ring
end GlobalTheory.CompanionTheory.LTPer.LogConv
