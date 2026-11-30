-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.key_column_leading_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:42:43.313268+00:00
-- url     : https://prove2.me/submissions/6c794014-f832-485b-b156-772979e25471

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_66.hex_ed.Thm_Formalism_MainNotions_G_symbolGeneratorData_depth_filtration_rename
import Theorems.hex_e3.hex_52.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_lower_bound
import Theorems.hex_fe.hex_8f.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_upper_bound
import Theorems.hex_82.hex_13.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_enum_strictMono
import Theorems.hex_82.hex_36.Thm_Formalism_MainNotions_G_symbolGeneratorData_rename_supported_tops
import Theorems.hex_8a.hex_d1.Thm_Formalism_MainNotions_G_symbolGeneratorData_substitution_rename_lift
import Theorems.hex_2b.hex_2c.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_weight_strictAnti
import Theorems.hex_79.hex_20.Thm_Formalism_MainNotions_G_symbolGeneratorData_letter_weight_pos
import Theorems.hex_e7.hex_be.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_substitution_weighted_homog
import Theorems.hex_c0.hex_d9.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_substitution_eq_rename
import Theorems.hex_7d.hex_5f.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_letter_count_pos
import Theorems.hex_a7.hex_f7.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_count_add_rank_le
import Theorems.hex_00.hex_80.Thm_Formalism_MainNotions_G_symbolGeneratorData_one_lt_prime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_39.hex_fb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_Cpow
import Theorems.hex_00.hex_1c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_map
import Theorems.hex_eb.hex_94.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mul
import Theorems.hex_d2.hex_3f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_isKeyProduct_of_isKey
import Theorems.hex_fe.hex_05.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_leading_part_normal_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (Cx : Ctx p n' r K O) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB2 : admB2 D) (hC1 : CoefficientValuationLemma D) (B : Fin (Mj Cx.Fr j) → ℕ)
    (Pth : PPath (r + K) (Mj Cx.Fr j) (LLs Cx.Fr j).toLetters B) (c : ℤ) (J : Finset (Fin (r + K))) :
    bc_KP Cx.S.w Cx.Fr Cx.Q Cx.g (keyLeadingPart Cx j Pth.mu c J) (oc (omL Cx.Fr j p) Pth.mu c) := by
  have : NeZero (Mj Cx.Fr j) := ⟨(segment_letter_count_pos Cx j).ne'⟩
  have hn : Even n' := Cx.hH.2.2.2.2
  have hp5 : 5 ≤ p := by have := Cx.hH.1; omega
  have hn1 : 1 ≤ n' := NeZero.one_le
  obtain ⟨hA, _, hord, htail, hle⟩ := hC1 p n' O Cx.S hp5 hn1 Cx.hO.1 (Mj Cx.Fr j) r K (LLs Cx.Fr j) B
    (Cx.Fr.fr j (r - 1)) (segment_count_add_rank_le Cx j) (letter_enum_strictMono Cx.Fr j).monotone (letter_enum_upper_bound Cx.Fr j) Pth Cx.g Cx.hg c
    (fun i i' hii _ _ => letter_enum_strictMono Cx.Fr j hii) J
  obtain ⟨_, hcomp⟩ := hB2 p O Cx.S (Mj Cx.Fr j) r K (LLs Cx.Fr j).toLetters B (omL Cx.Fr j p) (segment_count_add_rank_le Cx j)
    (letter_weight_strictAnti Cx.Fr j p (one_lt_prime Cx)) (letter_weight_pos Cx.Fr j p (one_lt_prime Cx)) Pth c J
  have hWH : IsWeightedHomogeneous (symWt (r := r) (K := K) (LLs Cx.Fr j).toLetters (omL Cx.Fr j p))
      (plTanCol O Pth.mu c J) (oc (omL Cx.Fr j p) Pth.mu c) := by
    rw [← hcomp]; exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have htail' : InWj Cx.S.w (liftSubst p n' O Cx.S.w r (LLs Cx.Fr j) Cx.g
      (KKc p n' (O := O) (LLs Cx.Fr j) Cx.g (Cx.Fr.fr j (r - 1)) Pth.mu c J) -
        C (algebraMap O (KK O) Cx.S.w ^ oc (omL Cx.Fr j p) Pth.mu c) *
          powSubst p (LLs Cx.Fr j) (Cx.Fr.fr j (r - 1)) (plTanCol O Pth.mu c J))
      (oc (omL Cx.Fr j p) Pth.mu c + 1) := htail
  have hle' : oc (omL Cx.Fr j p) Pth.mu c ≤ 2 * p ^ (Cx.Fr.fr j (r - 1) - eL Cx.Fr j 0).toNat := hle
  have hord' : ∀ g' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p n'), IsGLW g' →
      InWj Cx.S.w (liftSubst p n' O Cx.S.w r (LLs Cx.Fr j) g'
        (KKc p n' (O := O) (LLs Cx.Fr j) Cx.g (Cx.Fr.fr j (r - 1)) Pth.mu c J)) (oc (omL Cx.Fr j p) Pth.mu c) :=
    fun g' hg' => hord g' hg'
  have hka0 : keyLeadingPart Cx j Pth.mu c J = rename (rho Cx.Fr j (r + K))
      (C (algebraMap O (KK O) Cx.S.w ^ oc (omL Cx.Fr j p) Pth.mu c) *
          powSubst p (LLs Cx.Fr j) (Cx.Fr.fr j (r - 1)) (plTanCol O Pth.mu c J)) := by
    unfold keyLeadingPart
    rw [map_mul (rename (rho Cx.Fr j (r + K))), rename_C, segment_substitution_eq_rename, map_pow]
  refine isKeyProduct_of_isKey Cx.S.w Cx.Fr Cx.Q Cx.g
    (ka := rename (rho Cx.Fr j (r + K)) (KKc p n' (O := O) (LLs Cx.Fr j) Cx.g (Cx.Fr.fr j (r - 1)) Pth.mu c J))
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (rename_supported_tops Cx.Fr j _) ?_
  · exact (inA_iff_inWj0 (w := Cx.S.w) _).2 (depth_filtration_rename _ ((inA_iff_inWj0 (w := Cx.S.w) _).1 hA))
  · have h1 := Cx.hG j
    unfold zF at h1
    have h2 := letter_enum_lower_bound Cx.Fr j 0
    have h3 : (Cx.Fr.fr j (r - 1) - eL Cx.Fr j 0).toNat ≤ Cx.G' := by omega
    have h4 : p ^ (Cx.Fr.fr j (r - 1) - eL Cx.Fr j 0).toNat ≤ p ^ Cx.G' :=
      Nat.pow_le_pow_right (by have := one_lt_prime Cx; omega) h3
    unfold Ctx.Q
    omega
  · exact leading_part_normal_degree r _ _ _ (segment_substitution_weighted_homog Cx.Fr j p K O hn _ _ hWH)
  · have h1 := inWj_mul (inWj_Cpow (σ := TV n' (r + K)) (w := Cx.S.w) (oc (omL Cx.Fr j p) Pth.mu c))
      (inWj_map (w := Cx.S.w) (phSeg O K p Cx.Fr j (plnm Cx.Fr j O K (plTanCol O Pth.mu c J))))
    rw [add_zero] at h1
    exact h1
  · rw [hka0, substitution_rename_lift Cx.Fr j Cx.S.w hn, ← map_sub]
    exact depth_filtration_rename _ htail'
  · intro g' hg'
    show InWj Cx.S.w (subst p n' O Cx.S.w n' r g' _) _
    rw [substitution_rename_lift Cx.Fr j Cx.S.w hn]
    exact depth_filtration_rename _ (hord' g' hg')
  · rw [hka0]
    exact rename_supported_tops Cx.Fr j _
end Formalism.MainNotions.G.symbolGeneratorData
