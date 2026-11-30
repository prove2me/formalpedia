-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpair.pair_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:22:49.964257+00:00
-- url     : https://prove2.me/submissions/4393ba83-8e8f-4f4f-8aa3-87ab17b95f5d

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Theorems.hex_b6.hex_33.Thm_PositivityTheory_HtPt_Twpair_mul_mem_prodSpan
import Theorems.hex_bb.hex_74.Thm_P2M_PositivityTheory_HtPt_Twpair_extZero__mem_b11d666c4851
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_60.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_mul_mem_prodSpan
import Theorems.hex_87.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_BT_char_mem_hopfOrder
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
namespace PositivityTheory.HtPt.Twpair
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (T : Type) [CommGroup T] [Finite T] (H : Subgroup T) (A : Subalgebra R (H → R)) (β : T →* T →* Rˣ), IsHopfOrder A → (fun z : H × H => ((β z.1 z.2 : Rˣ) : R)) ∈ prodSpan A → (fun z : T × T => ((β z.1 z.2 : Rˣ) : R)) ∈ prodSpan (indOrder H.subtype A) := by
  intro R _ _ _ T _ _ H A β hA hβ
  classical
  have := Fintype.ofFinite (T ⧸ H)
  have h1 : ∀ t s : T, (fun w : H × H => ((β (t * w.1) (s * w.2) : Rˣ) : R)) ∈ prodSpan A := by
    intro t s
    have ha := char_mem_hopfOrder R H A hA ((β.flip s).comp H.subtype)
    have hb := char_mem_hopfOrder R H A hA ((β t).comp H.subtype)
    have := Submodule.smul_mem _ ((β t s : Rˣ) : R) (mul_mem_prodSpan ha hb hβ)
    convert this using 1
    funext w
    simp
    ring
  have key : ∀ (c : T ⧸ H) (x : T), c.out⁻¹ * x ∈ H ↔ c = (x : T ⧸ H) := by
    intro c x
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have e : (fun z : T × T => ((β z.1 z.2 : Rˣ) : R)) = ∑ c : (T ⧸ H) × (T ⧸ H),
      extZero₂ H c.1.out c.2.out (fun w : H × H => ((β (c.1.out * w.1) (c.2.out * w.2) : Rˣ) : R)) := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single ((z.1 : T ⧸ H), (z.2 : T ⧸ H))]
    · simp only [extZero₂]
      rw [dif_pos ⟨(key _ _).2 rfl, (key _ _).2 rfl⟩]
      simp only [mul_inv_cancel_left]
    · intro c _ hc
      simp only [extZero₂]
      rw [dif_neg]
      rintro ⟨a, b⟩
      exact hc (Prod.ext ((key _ _).1 a) ((key _ _).1 b))
    · simp
  rw [e]
  exact Submodule.sum_mem _ fun c _ => extZero₂_mem hA _ _ (h1 _ _)
end PositivityTheory.HtPt.Twpair
