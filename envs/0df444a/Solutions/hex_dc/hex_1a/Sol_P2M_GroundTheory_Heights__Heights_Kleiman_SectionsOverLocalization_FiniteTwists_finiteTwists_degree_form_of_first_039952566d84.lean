-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_FiniteTwists_finiteTwists_degree_form_of_first_039952566d84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:56.130198+00:00
-- url     : https://prove2.me/submissions/1d03ccc6-0275-47f0-bec4-e0b2edf01c2d

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_6c.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteTwistsDegreeFormOfFirst
import Theorems.hex_6e.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_powerSum_finite_f16eb407319a
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace FiniteTwists
theorem _root_.solution (hSeg : SegreBase.Statement) (hP : BundlePair.Statement)
    (hA : Kleiman.FiniteTwists.Statement.{0, 0}) : IndefiniteRowSideFullHecke.Kleiman2.FiniteTwists.Statement := by
  intro S _ K _ _ ι _ Ω _ _ y γ β n η hS hy hη hgen
  obtain ⟨hbase, hsec, hgenIff⟩ := hSeg S K ι Ω y hy
  obtain ⟨N, ⟨e⟩⟩ : ∃ N : ℕ, Nonempty ((∀ k, ι k) ≃ Fin (N + 1)) := by
    have : Nonempty (∀ k, ι k) := ⟨fun k => (hy k).choose⟩
    exact ⟨Fintype.card (∀ k, ι k) - 1, ⟨(Fintype.equivFin _).trans
      (finCongr (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm)⟩⟩
  obtain ⟨G, B, hGB, hgenB⟩ := hP S (Unit ⊕ K) (Sum.elim (fun _ : Unit => ∀ k, ι k) ι) Ω (segreJoin y)
    (Sum.inl ()) N e hbase (IndefiniteRowSideFullHecke.Kleiman2.pullDeg γ) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β)
  have hpd : ∀ b : ℕ, (IndefiniteRowSideFullHecke.Kleiman2.pullDeg γ + b • IndefiniteRowSideFullHecke.Kleiman2.pullDeg β : Unit ⊕ K → ℤ) =
      IndefiniteRowSideFullHecke.Kleiman2.pullDeg (γ + b • β) := by
    intro b
    funext o
    cases o <;> simp [IndefiniteRowSideFullHecke.Kleiman2.pullDeg]
  have hsecs : ∀ b : ℕ, (G.twist (B.pow b)).secs = secOver S y (γ + b • β) := by
    intro b
    rw [hGB b, hpd b, hsec]
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun hn => ?_
    subst hn
    obtain ⟨u, -, hu⟩ := hgen (fun k => (hy k).choose) (fun k => (hy k).choose_spec)
    simp at hu
  have hβ : ∀ j, η j ∈ secOver S (segreJoin y) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β) := fun j => by
    rw [hsec]
    exact hη j
  obtain ⟨hηB, hspan⟩ := (hgenB (r + 1) η).mp ⟨hβ, (hgenIff β (r + 1) η).mpr hgen⟩
  have hx : IndefiniteRowSideFullHecke.Kleiman2.blockVec (segreJoin y) (Sum.inl ()) ∘ e.symm ≠ 0 := by
    obtain ⟨i, hi⟩ := hbase.1 (Sum.inl ())
    intro h0
    apply hi
    have h1 := congrFun h0 (e i)
    change segreJoin y ⟨Sum.inl (), e.symm (e i)⟩ = 0 at h1
    have h2 : e.symm (e i) = i := e.symm_apply_apply i
    rw [h2] at h1
    exact h1
  obtain ⟨m, deg, gen, hgen1, hle⟩ := hA S Ω N _ G B r η hx hηB hspan
  exact powerSum_finite y γ β η _ hsecs deg gen hgen1 hle
end FiniteTwists
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
