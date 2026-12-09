-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ycond_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:41:34.844141+00:00
-- url     : https://prove2.me/submissions/918e8eb2-d337-4c7a-a1f6-f43795c1ad4b

import Definitions.hex_2e.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SegmentBlockOfMonomial
import Definitions.hex_36.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_YcondCongr
import Theorems.hex_ee.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_pair
import Theorems.hex_19.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_pow
import Theorems.hex_7b.hex_ce.Thm_Formalism_MainNotions_ColumnSystems_Pf_ycond_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {s r : ℕ}
variable {K : Type} [Field K] [CharZero K] [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : SegData s) (LL : ChainLetters (2 * s + 1)) (J : ℕ) (hW : ∀ i : Fin s, LL.vec (chW i) = true)
    (hE : ∀ i : Fin s, LL.vec (chE i) = false) (k : Fin S.t → ℕ) :
    ∏ l, pairU K r S l ^ k l ∈ YCond K (r := r) LL J
      ((∑ l, (k l : ℤ) * (pWt J (chW (uTop S l)) (chE (uTop S l)) : ℤ) : ℤ) : WithTop ℤ) :=
  ycond_prod LL J _ _ _ fun l _ => ycond_pow LL J _ (ycond_pair LL J _ _ (hW _) (hE _)) (k l)
end Formalism.MainNotions.ColumnSystems.Pf
