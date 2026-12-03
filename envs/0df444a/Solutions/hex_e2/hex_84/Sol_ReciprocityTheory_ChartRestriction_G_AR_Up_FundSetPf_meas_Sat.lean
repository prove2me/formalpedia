-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf.meas_Sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:12:10.235306+00:00
-- url     : https://prove2.me/submissions/5efd43c6-3334-41bb-93ec-725928eea351

import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_8e.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfD
import Definitions.hex_cf.hex_11.Def_Lemmata_GeneralBFactTer_Imports
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cpt_uniq
import Theorems.hex_4f.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_charB
import Theorems.hex_d4.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_det_cpt
import Theorems.hex_d5.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_ent
import Theorems.hex_b4.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_countable_GL
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Set
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x0 : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
theorem _root_.solution (ho : IsOrth X x0) {A : Set (V (nd X))} (hA : MeasurableSet A) (hAO : A ⊆ OmF X x0) :
    MeasurableSet (Sat X x0 A) := by
  have := countable_GL (E := E) (r := r)
  have hO : MeasurableSet (OmF X x0) := (ExF.isOpen_OmF X x0).measurableSet
  let T : X.Γ → Set (V (nd X) × V (nd X)) := fun δ => {p | p.1 ∈ OmF X x0 ∧ p.2 ∈ A ∧
    ∀ τ : X.Ψ, ∀ a c : Fin r, c < a → ((mat (cpt X x0 p.2) τ).adjugate *
      ((δ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat (cpt X x0 p.1) τ) a c = 0}
  have heq : Sat X x0 A = ⋃ δ : X.Γ, Prod.fst '' T δ := by
    ext z
    simp only [Sat, R, mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨hz, z', hz', δ, hδ, b, hb, h⟩
      exact ⟨⟨δ, hδ⟩, (z, z'), ⟨hz, hz', (charB δ (det_cpt X x0 hz) (det_cpt X x0 (hAO hz'))).mp ⟨b, hb, h⟩⟩, rfl⟩
    · rintro ⟨δ, ⟨p1, p2⟩, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, p2, h2, δ.1, δ.2, (charB δ.1 (det_cpt X x0 h1) (det_cpt X x0 (hAO h2))).mpr h3⟩
  rw [heq]
  refine MeasurableSet.iUnion fun δ => ?_
  have hcl : IsClosed {p : V (nd X) × V (nd X) | ∀ τ : X.Ψ, ∀ a c : Fin r, c < a → ((mat (cpt X x0 p.2) τ).adjugate *
      ((δ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat (cpt X x0 p.1) τ) a c = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun τ => isClosed_iInter fun a => isClosed_iInter fun c => isClosed_iInter fun _ =>
      isClosed_eq (cont_ent X x0 δ τ a c) continuous_const
  have hTm : MeasurableSet (T δ) := (measurable_fst hO).inter ((measurable_snd hA).inter hcl.measurableSet)
  refine MeasurableSet.image_of_continuousOn_injOn hTm continuous_fst.continuousOn ?_
  rintro ⟨z, z1⟩ ⟨hz, hz1, h1⟩ ⟨z', z2⟩ ⟨-, hz2, h2⟩ hzz
  obtain rfl : z = z' := hzz
  obtain ⟨b1, hb1, e1⟩ := (charB δ.1 (det_cpt X x0 hz) (det_cpt X x0 (hAO hz1))).mpr h1
  obtain ⟨b2, hb2, e2⟩ := (charB δ.1 (det_cpt X x0 hz) (det_cpt X x0 (hAO hz2))).mpr h2
  exact Prod.ext rfl (cpt_uniq X ho hb1 hb2 (e1.symm.trans e2))
end ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
