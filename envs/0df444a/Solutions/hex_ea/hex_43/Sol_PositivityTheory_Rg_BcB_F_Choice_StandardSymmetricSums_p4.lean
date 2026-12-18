-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums.p4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:52.94535+00:00
-- url     : https://prove2.me/submissions/ce1949e2-32d8-4d31-bf4c-571dcffae571

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_b0.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ValEqCard
import Theorems.hex_15.hex_6e.Thm_PositivityTheory_Rg_BcB_F_Choice_StandardSymmetricSums_lOf_eq
import Theorems.hex_07.hex_1a.Thm_PositivityTheory_Rg_BcB_F_Choice_StandardSymmetricSums_gg_lt
import Theorems.hex_3d.hex_7e.Thm_PositivityTheory_Rg_BcB_F_Choice_StandardSymmetricSums_gg_gt
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice
open PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums
namespace PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums
theorem _root_.solution {n : ℕ} (x : Fin n → ℤ) (hx : ∀ p q : Fin n, p < q → x q + 2 ≤ x p) (i j : Fin (n / 2)) (hij : i ≠ j) :
    gg x (loF n i) (loF n j) + gg x (loF n i) (hiF n j) + (gg x (hiF n i) (loF n j) + gg x (hiF n i) (hiF n j)) =
      2 * max (lOf x i) (lOf x j) := by
  have hi' := i.isLt; have hj' := j.isLt
  rw [lOf_eq, lOf_eq]
  rcases lt_or_gt_of_ne (fun h' => hij (Fin.ext h')) with h | h
  · have c1 : loF n i < loF n j := show i.val < j.val from h
    have c2 : loF n i < hiF n j := show i.val < n - 1 - j.val by omega
    have c3 : loF n j < hiF n i := show j.val < n - 1 - i.val by omega
    have c4 : hiF n j < hiF n i := show n - 1 - j.val < n - 1 - i.val by omega
    rw [gg_lt x _ _ c1, gg_lt x _ _ c2, gg_gt x _ _ c3, gg_gt x _ _ c4]
    have := hx _ _ c1; have := hx _ _ c4
    rw [max_eq_left (by linarith)]; ring
  · have c1 : loF n j < loF n i := show j.val < i.val from h
    have c2 : loF n i < hiF n j := show i.val < n - 1 - j.val by omega
    have c3 : loF n j < hiF n i := show j.val < n - 1 - i.val by omega
    have c4 : hiF n i < hiF n j := show n - 1 - i.val < n - 1 - j.val by omega
    rw [gg_gt x _ _ c1, gg_lt x _ _ c2, gg_gt x _ _ c3, gg_lt x _ _ c4]
    have := hx _ _ c1; have := hx _ _ c4
    rw [max_eq_right (by linarith)]; ring
end PositivityTheory.Rg.BcB.F.Choice.StandardSymmetricSums
