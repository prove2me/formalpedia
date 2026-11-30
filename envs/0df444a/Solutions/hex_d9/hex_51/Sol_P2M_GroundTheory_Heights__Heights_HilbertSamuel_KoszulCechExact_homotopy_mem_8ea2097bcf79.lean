-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_homotopy_mem_8ea2097bcf79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:55.421199+00:00
-- url     : https://prove2.me/submissions/eb2d47d7-e255-4fbe-a8ec-51cbdb509406

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
import Theorems.hex_b9.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_one_mul_mem_locPart_5f572428f9d9
import Theorems.hex_f9.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_neg_one_mul_mem_locPart_9f4846fb45f1
import Theorems.hex_a7.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_mem_kosPart_iff_251e5e01fa07
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_1c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_locPart_mul_dbd453cbd873
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
theorem _root_.solution {α c : K → ℤ} {n : ℕ}
    (v : ∀ I : KH.Cell K ι n, Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V))
    (hv : ∀ I j, v I j ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I.1) (-α))
    {p : ℕ} (φ : KosC S ι V R p n) (hφ : φ ∈ kosPart S ι V R α c p n) :
    homotopy v p φ ∈ kosPart S ι V R α c (p + 1) n := by
  rw [mem_kosPart_iff] at hφ ⊢
  intro J I
  refine Submodule.sum_mem _ fun j _ => ?_
  split_ifs with hj
  · have hm := GenTwistGenerated.locPart_mul (hv I j)
      (hφ ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2, Nat.add_sub_cancel]⟩ I)
    have e : -α + (c - (p : ℤ) • α) = c - ((p + 1 : ℕ) : ℤ) • α := by
      funext k
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e] at hm
    unfold kosSign
    rcases neg_one_pow_eq_or ℤ ((J.1.erase j).filter (· < j)).card with h | h
    · rw [h, Int.cast_one]
      exact one_mul_mem_locPart hm
    · rw [h, Int.cast_neg, Int.cast_one]
      exact neg_one_mul_mem_locPart hm
  · exact Submodule.zero_mem _
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechExact
