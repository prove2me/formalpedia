-- Prove2me | solution 1 for GlobalTheory.ChartField.coord_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:17.623837+00:00
-- url     : https://prove2.me/submissions/8059c0c7-cee8-4e09-adde-2f788d2bc479

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_a7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NabValNTransport
import Theorems.hex_d4.hex_20.Thm_GlobalTheory_ChartField_ac_gen
import Theorems.hex_d7.hex_3d.Thm_GlobalTheory_ChartField_gen_ac
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_86.hex_75.Thm_GlobalTheory_FrameBiextId_ac_val
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_55.hex_9b.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtTwoPoints_genericPoints
import Theorems.hex_a0.hex_e2.Thm_GlobalTheory_FrameBiextId_gen_val
import Theorems.hex_c0.hex_b1.Thm_GlobalTheory_FrameBiextId_op_val
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_fe.hex_70.Thm_GlobalTheory_FrameBiextId_sq_op
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_FrameRatioAdj_ac_ac
import Theorems.hex_cb.hex_00.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp_inv__19d087a4f878
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b5.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_comp_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
open GlobalTheory.ChartCmp GlobalTheory.ChartVal GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartField
variable {k : Type} [CommRing k] {d n : ℕ}
namespace GlobalTheory.ChartField
theorem _root_.solution (α β α' β' : Q k d 1) (h : IsInvPair α.1 β.1) (h' : IsInvPair α'.1 β'.1) :
    IsInvPair (ac α β').1 (ac α' β).1 ∧ ac (ac α β') α' = α ∧
    (∀ F F' L : Q k d 2, op F (ac α (gen 0 : Q k d 2)) (ac α (gen 1)) = ac α L →
      op F' (ac α' (gen 0 : Q k d 2)) (ac α' (gen 1)) = ac α' L → ∀ i, F'.1 i = transF F.1 (ac α β').1 (ac α' β).1 i) ∧
    ∀ A A' D : Q k d 1, ac A α = ac α D → ac A' α' = ac α' D →
      A'.1 = comp1 (ac α' β).1 (comp1 A.1 (ac α β').1) := by
  have i1 : ∀ {l} (u : Q k d l), ac α (ac β u) = u := fun u => Subtype.ext (by
    rw [ac_val, ac_val]; exact gt_comp_inv h _ u.2)
  have i2 : ∀ {l} (u : Q k d l), ac β (ac α u) = u := fun u => Subtype.ext (by
    rw [ac_val, ac_val]; exact gt_comp_inv' h _ u.2)
  have i1' : ∀ {l} (u : Q k d l), ac α' (ac β' u) = u := fun u => Subtype.ext (by
    rw [ac_val, ac_val]; exact gt_comp_inv h' _ u.2)
  have i2' : ∀ {l} (u : Q k d l), ac β' (ac α' u) = u := fun u => Subtype.ext (by
    rw [ac_val, ac_val]; exact gt_comp_inv' h' _ u.2)
  have j : ∀ {a b : Q k d 1}, (∀ u : Q k d 1, ac a (ac b u) = u) → ac a b = gen 0 := fun {a b} e => by
    rw [← e (gen 0), ac_gen]
  refine ⟨⟨(ac α β').2, (ac α' β).2, ?_, ?_⟩, ?_, fun F F' L e e' => ?_, fun A A' D e e' => ?_⟩
  · rw [← ac_val, FrameRatioAdj.ac_ac, ← FrameRatioAdj.ac_ac β', j i2', gen_ac, j i1, gen_val]
  · rw [← ac_val, FrameRatioAdj.ac_ac, ← FrameRatioAdj.ac_ac β, j i2, gen_ac, j i1', gen_val]
  · rw [FrameRatioAdj.ac_ac, j i2', ac_gen]
  · have c := congrArg (sq ![ac β' (gen 0 : Q k d 2), ac β' (gen 1)]) e
    have c' := congrArg (sq ![ac β' (gen 0 : Q k d 2), ac β' (gen 1)]) e'
    simp only [sq_op, sq_ac, sq_gen, Matrix.cons_val, i1'] at c c'
    have : F' = ac (ac α' β) (op F (ac (ac α β') (gen 0 : Q k d 2)) (ac (ac α β') (gen 1))) := by
      simp only [FrameRatioAdj.ac_ac, c, i2, ← c']
      exact Subtype.ext (funext fun i => (formalSeriesValueAtTwoPoints_genericPoints _).symm)
    intro i
    rw [this]
    simp only [ac_val (ac α' β), op_val, ac_val (ac α β'), gen_val]
    rfl
  · rw [← ac_val, ← ac_val, ← FrameRatioAdj.ac_ac A, e, FrameRatioAdj.ac_ac, FrameRatioAdj.ac_ac, i2,
      ← FrameRatioAdj.ac_ac, ← e', FrameRatioAdj.ac_ac, j i1', ac_gen]
end GlobalTheory.ChartField
