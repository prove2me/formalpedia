-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.fixed_symbol_normal_degree_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:04:59.207578+00:00
-- url     : https://prove2.me/submissions/5fe4555e-645d-4faa-965d-6b794424fd0d

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
import Theorems.hex_49.hex_90.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_mul
import Theorems.hex_d4.hex_4d.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_pow
import Theorems.hex_85.hex_ec.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_prod
import Theorems.hex_5c.hex_e5.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_det_pmat
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
import Theorems.hex_a1.hex_c8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_window_holds_even_tops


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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (p : ℕ) [NeZero n'] {r : ℕ} (F : Frames n' r) {L₁ N₁ : ℕ} (hV : F.Valid L₁ N₁) (hn : Even n')
    (hr : 1 ≤ r) (hrk : r ≤ k) (c' Q : ℕ) : SPR R p F hrk c' Q ∈ NDsub R n' k r 0 := by
  have h1 : ∀ j : ℤ, (pmat R hrk (fun l => posOf n' (F.fr j l.val))
      (fun l => p ^ (zF F j - F.fr j l.val).toNat)).det ∈ NDsub R n' k r 0 := fun j =>
    normal_degree_zero_det_pmat hrk _ _ fun l => (posOf_even hn _).2 (hV.2.2.2.2.1 j l.val l.isLt).2
  have h2 : ∀ s : ℤ, (pmat R hrk (fun l => posOf n' (Arow F s l.val))
      (fun l => p ^ (s - Arow F s l.val).toNat)).det ∈ NDsub R n' k r 0 := fun s =>
    normal_degree_zero_det_pmat hrk _ _ fun l => (posOf_even hn _).2 (window_holds_even_tops n' r F L₁ N₁ hV hn hr s l.val l.isLt).1
  unfold SPR
  exact normal_degree_zero_mul (normal_degree_zero_mul (normal_degree_zero_pow (normal_degree_zero_prod _ _ fun j _ => normal_degree_zero_pow (h1 _) _) _)
    (normal_degree_zero_prod _ _ fun j _ => normal_degree_zero_pow (h1 _) _)) (normal_degree_zero_prod _ _ fun s _ => normal_degree_zero_pow (h2 _) _)
end Formalism.MainNotions.TestSideCounting
