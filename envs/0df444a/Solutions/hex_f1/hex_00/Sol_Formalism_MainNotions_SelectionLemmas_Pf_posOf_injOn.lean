-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.posOf_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:16:28.162634+00:00
-- url     : https://prove2.me/submissions/70367cf8-62d2-4ae9-bce7-84f6d724c2a5

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_c8.hex_8d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_val
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {n' : ℕ} [NeZero n'] (a : ℤ) :
    Set.InjOn (posOf n') (Set.Ioc a (a + n')) := by
  intro x hx y hy hxy
  have h1 := posOf_val n' x
  have h2 := posOf_val n' y
  rw [hxy] at h1
  rw [Set.mem_Ioc] at hx hy
  have hmod : Int.ModEq n' y x := (h1.symm.trans h2).symm
  obtain ⟨c, hc⟩ := Int.ModEq.dvd hmod
  have hn : (0 : ℤ) < n' := by exact_mod_cast NeZero.pos n'
  have hc1 : c < 1 := by
    by_contra h
    push_neg at h
    have : (n' : ℤ) * 1 ≤ n' * c := mul_le_mul_of_nonneg_left h hn.le
    omega
  have hc2 : -1 < c := by
    by_contra h
    push_neg at h
    have : (n' : ℤ) * c ≤ n' * (-1) := mul_le_mul_of_nonneg_left h hn.le
    omega
  have : c = 0 := by omega
  subst this
  omega
end Formalism.MainNotions.SelectionLemmas.Pf
