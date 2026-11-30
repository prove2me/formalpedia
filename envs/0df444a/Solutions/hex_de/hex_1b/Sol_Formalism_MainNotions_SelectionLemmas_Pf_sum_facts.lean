-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:38.565373+00:00
-- url     : https://prove2.me/submissions/d1f394bd-d9ad-419a-9cd9-23aba42ec781

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_48.hex_c8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_prodQ
import Theorems.hex_c7.hex_a8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_thirty_two_Y_le_a
import Theorems.hex_3f.hex_c9.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_kP
import Theorems.hex_37.hex_8a.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_compA
import Theorems.hex_ba.hex_67.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_compW
import Theorems.hex_1c.hex_65.Thm_Formalism_MainNotions_SelectionLemmas_Pf_J_le_card_TT_of_valid
import Theorems.hex_f5.hex_ec.Thm_Formalism_MainNotions_SelectionLemmas_Pf_prod_tiling
import Theorems.hex_ef.hex_3d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_LLsub
import Theorems.hex_16.hex_19.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_frlate
import Theorems.hex_c2.hex_28.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_perW
import Theorems.hex_c6.hex_39.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_split
import Theorems.hex_a3.hex_35.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_uniqP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (hLa : (1088 : ℝ) ≤ X.CLa) (hk : (1088 : ℝ) ≤ X.Ck) : SumFacts X p K where
  tiling := prod_tiling X hX.valid
  split := sum_split X hX.valid
  LLsub := sum_LLsub X hX.valid
  frlate := sum_frlate X hX.valid
  uniqP := sum_uniqP X p K hX.valid
  kP := sum_kP hX hLa hk
  compA := sum_compA hX hLa hk
  compW := sum_compW hX hLa hk
  prodQ := sum_prodQ hX
  perW := sum_perW X p K hX.valid
  JN := J_le_card_TT_of_valid X hX.valid
  a32 := thirty_two_Y_le_a hX
end Formalism.MainNotions.SelectionLemmas.Pf
