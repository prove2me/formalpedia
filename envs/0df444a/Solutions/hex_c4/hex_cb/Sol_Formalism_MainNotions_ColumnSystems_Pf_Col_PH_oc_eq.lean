-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.PH.oc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:47.946428+00:00
-- url     : https://prove2.me/submissions/593359d5-fff6-49e8-a8d4-b022b7197658

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Theorems.hex_85.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_not_costly_zero
import Theorems.hex_4f.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_costly_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
namespace PH
theorem _root_.solution (h : PH vecc B ka nu) (om : Fin (N + 1) → ℕ) (c : ℤ) :
    oc om (muP nu ka) c = ∑ i : Fin N, if colH (ka i.castSucc) c < colH (ka i.succ) c then om i.succ else 0 := by
  classical
  unfold oc
  rw [Fin.sum_univ_succ, if_neg (h.not_costly_zero c), zero_add]
  exact Finset.sum_congr rfl fun i _ => if_congr (h.costly_succ i c) rfl rfl
end PH
end Formalism.MainNotions.ColumnSystems.Pf.Col
