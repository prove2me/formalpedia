-- Prove2me | solution 1 for LevelTowerAlt.Bdd.isPsh_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:05:31.363629+00:00
-- url     : https://prove2.me/submissions/bec56829-c6f4-46fa-ae88-45a8e0480276

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_81.hex_be.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LimsupAddTendsto
import Theorems.hex_ca.hex_cf.Thm_LevelTowerAlt_Bdd_limsup_add_tendsto
import Theorems.hex_6f.hex_84.Thm_GlobalTheory_CompanionTheory_AnForm_PshLocal_isPsh_mono
import Theorems.hex_d0.hex_b6.Thm_GlobalTheory_T_plurisubharmonic_local
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3d.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_congr_05465f95f447
import Theorems.hex_ce.hex_92.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_mono_158b3583c42f
import Theorems.hex_2d.hex_b6.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_nebot_diff
import Theorems.hex_de.hex_71.Thm_ReciprocityTheory_AnForm_A_pshExtension_thm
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



set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.AnForm.A (IsPsh coordDiv limsupExt molli shrink polyMax)
open LevelTowerAlt LevelTowerAlt.Bdd
namespace LevelTowerAlt.Bdd
theorem _root_.solution {n : ℕ} {T : Set (Fin n → ℂ)} (hT : IsOpen T) (hT1 : T ⊆ ball 0 1) (S : Finset (Fin n))
    {q g g' : (Fin n → ℂ) → ℝ} {C : ℝ} (hq : ContinuousOn q T) (hg : ∀ v ∈ T \ coordDiv S, |g v| ≤ C)
    (hc : ContinuousOn (fun v => q v + g v) (T \ coordDiv S)) (hp : IsPsh (T \ coordDiv S) fun v => q v + g v)
    (h1 : ∀ v ∈ T \ coordDiv S, g' v = g v)
    (h2 : ∀ v ∈ T, v ∈ coordDiv S → g' v = limsup g (𝓝[T \ coordDiv S] v)) :
    IsPsh T fun v => q v + g' v := by
  refine GlobalTheory.T.plurisubharmonic_local n T _ hT fun v₀ hv₀ => ?_
  obtain ⟨δ, hδ, hδT⟩ := nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hv₀)
  obtain ⟨Mq, hMq⟩ := (isCompact_closedBall v₀ δ).exists_bound_of_continuousOn (hq.mono hδT)
  have hUT : ball v₀ δ ⊆ T := ball_subset_closedBall.trans hδT
  have hD : ball v₀ δ \ coordDiv S ⊆ T \ coordDiv S := sdiff_subset_sdiff_left hUT
  have hab : ∀ v ∈ ball v₀ δ \ coordDiv S, |q v + g v| ≤ Mq + C := fun v hv =>
    (abs_add_le _ _).trans (add_le_add (hMq v (ball_subset_closedBall hv.1)) (hg v (hD hv)))
  have hext := (ReciprocityTheory.AnForm.A.pshExtension_thm n S (ball v₀ δ) (fun v => q v + g v) |Mq + C| isOpen_ball
    (hUT.trans hT1) (hc.mono hD) (GroundTheory.Heights₂.Heights.Regular.isPsh_mono hp hD) fun y hy => by
      have hy1 : ‖y‖ < 1 := by simpa using hT1 (hUT hy.1)
      have hs : 0 ≤ ∑ i ∈ S, Real.log ‖y i‖⁻¹ := Finset.sum_nonneg fun i _ => by
        rw [Real.log_inv]
        exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) ((norm_le_pi_norm y i).trans hy1.le))
      have hL : 1 ≤ Real.log (Real.exp 1 + ∑ i ∈ S, Real.log ‖y i‖⁻¹) := by
        have := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hs (a := Real.exp 1))
        rwa [Real.log_exp] at this
      exact (((le_abs_self _).trans (hab y hy)).trans (le_abs_self _)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hL)).2 (Mq + C)
  refine ⟨ball v₀ δ, isOpen_ball, mem_ball_self hδ, GroundTheory.Heights₂.Heights.Regular.isPsh_congr (fun v hv => ?_) hext⟩
  have hmax : ∀ y ∈ ball v₀ δ \ coordDiv S, max (q y + g y) (-(Mq + C)) = q y + g y := fun y hy =>
    max_eq_left (abs_le.1 (hab y hy)).1
  unfold limsupExt
  split_ifs with hS
  · have hf : 𝓝[ball v₀ δ \ coordDiv S] v = 𝓝[T \ coordDiv S] v :=
      nhdsWithin_eq_nhdsWithin' (isOpen_ball.mem_nhds hv) (Set.ext fun y =>
        ⟨fun h => ⟨hD h.1, h.2⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.2⟩⟩)
    have := ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.nebot_diff (S := S) hT (hUT hv)
    rw [limsup_congr (v := fun y => q y + g y) (eventually_nhdsWithin_of_forall hmax), hf]
    show _ = q v + g' v
    rw [h2 v (hUT hv) hS]
    exact limsup_add_tendsto ((hq.continuousAt (hT.mem_nhds (hUT hv))).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hg)
  · show max (q v + g v) (-(Mq + C)) = q v + g' v
    rw [hmax v ⟨hv, hS⟩, h1 v ⟨hUT hv, hS⟩]
end LevelTowerAlt.Bdd
