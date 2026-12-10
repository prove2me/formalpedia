-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.plSum_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:10.581592+00:00
-- url     : https://prove2.me/submissions/ea30d0c2-75b1-4493-abec-baab3a8a53d1

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_91.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSum
import Theorems.hex_c5.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_pl_sum
import Theorems.hex_00.hex_f6.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_PS_even
import Theorems.hex_ae.hex_6d.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_nuS_zero
import Theorems.hex_e0.hex_18.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_nuS_one
import Theorems.hex_3e.hex_77.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_nuS_step
import Theorems.hex_4c.hex_e6.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_nuS_cov
import Theorems.hex_c1.hex_4f.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_nuS_last
import Theorems.hex_aa.hex_77.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_nonneg
import Theorems.hex_de.hex_ba.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_lev_zero
import Theorems.hex_a0.hex_2c.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_phiS_odd
import Theorems.hex_aa.hex_95.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_phiS_zero
import Theorems.hex_00.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_sum_fin_odd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X} (L : LvDat C0 CE1 CE2 mu X β)
  (j : Fin (numSeg X.TT)) (y : Tx X.m (L.LL j))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (h : Col.PH (L.LL j).vec (L.LL j).deg y.1.1.mu (nuS C0 CE1 CE2 mu X β j)) :
    ∑ c ∈ colsS C0 CE1 CE2 mu X β j y.1.1.mu, plS C0 CE1 CE2 mu X β j c =
      Finsupp.single ((topStart X j, true), 0) ((X.seg C0 CE1 CE2 j).Qj X.p * (a0Z C0 CE1 CE2 mu X β j).toNat) +
      ∑ i : Fin (segS X.TT j), Finsupp.single ((topOdd X j i, true), 0)
        ((X.seg C0 CE1 CE2 j).P X.p i * zxS C0 CE1 CE2 X β j i) := by
  have hsub : Finset.Icc 1 (nuS C0 CE1 CE2 mu X β j (2 * segS X.TT j + 1 + 1)) ⊆
      colsS C0 CE1 CE2 mu X β j y.1.1.mu := by
    unfold colsS
    exact Finset.subset_union_right
  have e0 := pl_sum (nuS C0 CE1 CE2 mu X β j) (h.nonneg 0) h.numono (2 * segS X.TT j + 1 + 1) _ hsub
    (fun t => phiS X j (t, Fin.castAdd X.m 0)) (PS X j)
  refine Eq.trans e0 ?_
  rw [Fin.sum_univ_succ]
  have t0 : (Finsupp.single (phiS X j ((0 : Fin (2 * segS X.TT j + 1 + 1)), Fin.castAdd X.m 0))
      (PS X j 0 * (nuS C0 CE1 CE2 mu X β j (0 + 1) - nuS C0 CE1 CE2 mu X β j 0).toNat) : MonH X) =
      Finsupp.single ((topStart X j, true), 0)
        ((X.seg C0 CE1 CE2 j).Qj X.p * (a0Z C0 CE1 CE2 mu X β j).toNat) := by
    rw [phiS_zero, nuS_one, nuS_zero, sub_zero]
    congr 2
    exact lev_zero X j C0 CE1 CE2
  have tE : ∀ l : Fin (segS X.TT j),
      (Finsupp.single (phiS X j ((⟨2 * l.val, by have := l.2; omega⟩ : Fin (2 * segS X.TT j + 1)).succ, Fin.castAdd X.m 0))
        (PS X j (⟨2 * l.val, by have := l.2; omega⟩ : Fin (2 * segS X.TT j + 1)).succ *
          (nuS C0 CE1 CE2 mu X β j (2 * l.val + 1 + 1) - nuS C0 CE1 CE2 mu X β j (2 * l.val + 1)).toNat) : MonH X) =
      Finsupp.single ((topOdd X j l, true), 0) ((X.seg C0 CE1 CE2 j).P X.p l * zxS C0 CE1 CE2 X β j l) := by
    intro l
    have e1 : phiS X j ((⟨2 * l.val, by have := l.2; omega⟩ : Fin (2 * segS X.TT j + 1)).succ, Fin.castAdd X.m 0) =
        ((topOdd X j l, true), 0) := phiS_odd X j l
    rw [e1, PS_even C0 CE1 CE2, nuS_step, add_sub_cancel_left, Int.toNat_natCast]
  rw [sum_fin_odd]
  refine congrArg₂ (· + ·) t0 ?_
  have tL : (Finsupp.single (phiS X j ((⟨2 * segS X.TT j, by omega⟩ : Fin (2 * segS X.TT j + 1)).succ, Fin.castAdd X.m 0))
        (PS X j (⟨2 * segS X.TT j, by omega⟩ : Fin (2 * segS X.TT j + 1)).succ *
          (nuS C0 CE1 CE2 mu X β j (2 * segS X.TT j + 1 + 1) - nuS C0 CE1 CE2 mu X β j (2 * segS X.TT j + 1)).toNat) :
        MonH X) = 0 := by
    rw [nuS_last, sub_self, Int.toNat_zero, mul_zero, Finsupp.single_zero]
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) tL) (add_zero _)
  refine Eq.trans (congrArg₂ (· + ·) (tE l) ?_) (add_zero _)
  show (Finsupp.single _ (_ * (nuS C0 CE1 CE2 mu X β j (2 * l.val + 1 + 1 + 1) -
    nuS C0 CE1 CE2 mu X β j (2 * l.val + 1 + 1)).toNat) : MonH X) = 0
  rw [nuS_cov, sub_self, Int.toNat_zero, mul_zero, Finsupp.single_zero]
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
