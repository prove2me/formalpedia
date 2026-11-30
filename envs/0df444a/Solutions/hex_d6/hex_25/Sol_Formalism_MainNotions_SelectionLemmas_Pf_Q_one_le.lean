-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.Q_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:14:15.071709+00:00
-- url     : https://prove2.me/submissions/a2dfdbf5-9342-4e57-a4f3-3196cf34c629

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_74.hex_98.Thm_Formalism_MainNotions_SelectionLemmas_Pf_eFr_mem_letters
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
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
variable {X p K}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution [NeZero r] (hX : X.Hyp p K) : 1 ≤ X.Q := by
  have h := hX.twist 0 (eFr X.F 0) (eFr_mem_letters hX 0)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast hX.prime.one_lt.le
  exact le_trans (one_le_pow₀ hp) h
end Formalism.MainNotions.SelectionLemmas.Pf
