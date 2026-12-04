-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annEval_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:39:16.991238+00:00
-- url     : https://prove2.me/submissions/a0a6454e-e329-40de-960f-3a5ce8947f30

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_83.hex_54.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_annNorm__Ann_bf0ebb51191a
import Theorems.hex_bc.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_coeAnn
import Theorems.hex_9e.hex_f1.Thm_GroundTheory_PAdicHodge_TeichLift_norm_annEval_le
import Theorems.hex_48.hex_40.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annEval__Ann_aabbe0962dd7
import Theorems.hex_14.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bdd_approx_ann
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_af.hex_e3.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_add_le
import Theorems.hex_18.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coeAnn
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul
import Theorems.hex_0b.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_neg
import Theorems.hex_df.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_nonneg
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_a1.hex_fb.Thm_GroundTheory_PAdicHodge_TeichLift_coe_teich_mul_mem_Econ
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_f2.hex_b8.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_annNorm_sub
import Theorems.hex_77.hex_fb.Thm_GroundTheory_PAdicHodge_TeichLift_exists_limit_ann
import Theorems.hex_07.hex_eb.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_teich_mul_int_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_17.hex_d2.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_bddB_eq___mul_add_6d3e9472df63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annIoc
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coreVal_coreOf
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.Ann ρ0 σ0) :
    T.annEval hξ hr x = 0 ↔ ∃ y, x = T.ξAnn ξ * y := by
  constructor
  swap
  · rintro ⟨y, rfl⟩
    rw [map_mul, T.annEval_ξAnn hξ hr, zero_mul]
  intro hx0
  have hr0 := T.ptRad_pos' hξ
  have key : ∀ j : ℕ, ∃ (N : ℕ) (U : Γ) (hU : T.IsBddElt U), ∀ r : AnnRad ρ0 σ0,
      T.annNorm ρ0 σ0 r (x - T.coeAnn ⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩) < 1 / (j + 1) :=
    fun j => T.exists_bdd_approx_ann x Nat.one_div_pos_of_nat
  choose N U hU hUx using key
  set b : ℕ → T.Ann ρ0 σ0 := fun j => T.coeAnn ⟨T.bddB (U j) (N j), T.bddB_mem_Econ (hU j) (N j) ρ0⟩
    with hbdef
  have hbx : ∀ r : AnnRad ρ0 σ0, Tendsto (fun j => T.annNorm ρ0 σ0 r (x - b j)) atTop (𝓝 0) :=
    fun r => squeeze_zero (fun j => T.annNorm_nonneg r _) (fun j => (hUx j r).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

  set v : ℕ → T.UntiltField hξ := fun j => T.ptEvalB hξ (T.bddB (U j) (N j)) with hvdef
  have hvn : Tendsto (fun j => ‖v j‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) (hbx (T.ptAnnRad hr))
    have e : v j = -T.annEval hξ hr (x - b j) := by
      rw [map_sub, hx0, zero_sub, neg_neg, hbdef, annEval_coeAnn]
    rw [e, norm_neg]
    exact T.norm_annEval_le hξ hr _
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 (hvn.eventually (ge_mem_nhds one_pos))

  have loc : ∀ j, ∃ (Y : Γ) (hY : T.IsBddElt Y) (e : T.Econ ρ0), J0 ≤ j →
      b j = T.ξAnn ξ * T.coeAnn ⟨T.bddB Y (N j), T.bddB_mem_Econ hY (N j) ρ0⟩ + T.coeAnn e ∧
        ∀ r : AnnRad ρ0 σ0, T.annNorm ρ0 σ0 r (T.coeAnn e) ≤ ‖v j‖ := by
    intro j
    by_cases hj : J0 ≤ j
    · obtain ⟨Y, hY, z, hz, V, hV, hUY⟩ := T.exists_bddB_eq_ξ_mul_add hξ (hU j) (N j) (hJ0 j hj)
      have hz1 : ‖z‖ ≤ 1 := hz ▸ hJ0 j hj
      refine ⟨Y, hY, ⟨_, T.coe_teich_mul_mem_Econ hz1 hV⟩, fun _ => ⟨?_, fun r => ?_⟩⟩
      · simp only [hbdef, ξAnn, ← map_mul, ← map_add]
        congr 1
        exact Subtype.ext hUY
      · rw [annNorm_coeAnn]
        show gaussNorm (T.coeffB (algebraMap Γ T.B (T.teich z * V))) r ≤ ‖v j‖
        rw [coeffB_algebraMap, ← hz]
        exact T.gaussNorm_teich_mul_int_le hV (σ0.2.1.trans_le r.2.1) (r.2.2.trans_lt ρ0.2.2)
    · exact ⟨0, ⟨1, one_ne_zero, by simp, by simp [T.int.zero_mem]⟩, 0, fun h => absurd h hj⟩
  choose Y hY e he using loc
  set y : ℕ → T.Ann ρ0 σ0 := fun j => T.coeAnn ⟨T.bddB (Y j) (N j), T.bddB_mem_Econ (hY j) (N j) ρ0⟩
    with hydef
  have hξy : ∀ r : AnnRad ρ0 σ0, Tendsto (fun j => T.annNorm ρ0 σ0 r (x - T.ξAnn ξ * y j)) atTop (𝓝 0) := by
    intro r
    have hmax : Tendsto (fun j => max (T.annNorm ρ0 σ0 r (x - b j)) ‖v j‖) atTop (𝓝 0) := by
      simpa using (hbx r).max hvn
    refine squeeze_zero' (Eventually.of_forall fun j => T.annNorm_nonneg r _) ?_ hmax
    filter_upwards [eventually_ge_atTop J0] with j hj
    obtain ⟨hbj, hej⟩ := he j hj
    have : x - T.ξAnn ξ * y j = (x - b j) + T.coeAnn (e j) := by
      rw [hbj]; simp only [hydef]; ring
    rw [this]
    exact (T.annNorm_add_le _ _ _).trans (max_le_max le_rfl (hej r))

  have hcau : ∀ r : AnnRad ρ0 σ0, ∀ ε > 0, ∃ J, ∀ j ≥ J, ∀ k ≥ J, T.annNorm ρ0 σ0 r (y j - y k) ≤ ε := by
    intro r ε hε
    have hεr : 0 < ε * T.ptRad ξ := mul_pos hε hr0
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hξy r).eventually (gt_mem_nhds hεr))
    refine ⟨J, fun j hj k hk => ?_⟩
    have hjk : T.annNorm ρ0 σ0 r (T.ξAnn ξ * (y j - y k)) < ε * T.ptRad ξ := by
      have e2 : T.ξAnn ξ * (y j - y k) = -(x - T.ξAnn ξ * y j) + (x - T.ξAnn ξ * y k) := by ring
      rw [e2]
      refine (T.annNorm_add_le _ _ _).trans_lt (max_lt ?_ (hJ k hk))
      rw [annNorm_neg]; exact hJ j hj
    rw [annNorm_mul] at hjk
    have hξge := T.ptRad_le_annNorm_ξAnn hξ r
    by_contra hcon
    have hcon' := not_le.1 hcon
    have := mul_le_mul hξge hcon'.le hε.le (T.annNorm_nonneg r _)
    linarith
  obtain ⟨y₀, hy₀⟩ := T.exists_limit_ann fun ε hε => by
    obtain ⟨J1, h1⟩ := hcau (annIn ρ0 σ0) ε hε
    obtain ⟨J2, h2⟩ := hcau (annOut ρ0 σ0) ε hε
    exact ⟨max J1 J2, fun j hj k hk => ⟨h1 j (le_of_max_le_left hj) k (le_of_max_le_left hk),
      h2 j (le_of_max_le_right hj) k (le_of_max_le_right hk)⟩⟩
  refine ⟨y₀, T.eq_of_annNorm_sub ?_ ?_⟩
  all_goals
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (T.annNorm_nonneg _ _)
    rw [zero_add]
  · obtain ⟨J1, hJ1⟩ := eventually_atTop.1 ((hξy (annIn ρ0 σ0)).eventually (gt_mem_nhds hε))
    have hB : T.annNorm ρ0 σ0 (annIn ρ0 σ0) (T.ξAnn ξ) * ε / (T.annNorm ρ0 σ0 (annIn ρ0 σ0) (T.ξAnn ξ) + 1)
        < ε := by
      have hξ0 := T.annNorm_nonneg (annIn ρ0 σ0) (T.ξAnn ξ)
      rw [mul_div_assoc]
      calc T.annNorm ρ0 σ0 (annIn ρ0 σ0) (T.ξAnn ξ) * (ε / (T.annNorm ρ0 σ0 (annIn ρ0 σ0) (T.ξAnn ξ) + 1))
          < (T.annNorm ρ0 σ0 (annIn ρ0 σ0) (T.ξAnn ξ) + 1) * (ε / (T.annNorm ρ0 σ0 (annIn ρ0 σ0) (T.ξAnn ξ) + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε := by field_simp
    have hpos : 0 < ε / (T.annNorm ρ0 σ0 (annIn ρ0 σ0) (T.ξAnn ξ) + 1) := by
      have := T.annNorm_nonneg (annIn ρ0 σ0) (T.ξAnn ξ); positivity
    obtain ⟨J2, hJ2⟩ := eventually_atTop.1 (((hy₀ (annIn ρ0 σ0)).eventually (gt_mem_nhds hpos)))
    set j := max J1 J2
    have e : x - T.ξAnn ξ * y₀ = (x - T.ξAnn ξ * y j) + T.ξAnn ξ * (y j - y₀) := by ring
    rw [e]
    refine (T.annNorm_add_le _ _ _).trans (max_le (hJ1 j (le_max_left _ _)).le ?_)
    rw [annNorm_mul]
    exact (mul_le_mul_of_nonneg_left (hJ2 j (le_max_right _ _)).le (T.annNorm_nonneg _ _)).trans
      (by rw [← mul_div_assoc]; exact hB.le)
  · obtain ⟨J1, hJ1⟩ := eventually_atTop.1 ((hξy (annOut ρ0 σ0)).eventually (gt_mem_nhds hε))
    have hB : T.annNorm ρ0 σ0 (annOut ρ0 σ0) (T.ξAnn ξ) * ε / (T.annNorm ρ0 σ0 (annOut ρ0 σ0) (T.ξAnn ξ) + 1)
        < ε := by
      have hξ0 := T.annNorm_nonneg (annOut ρ0 σ0) (T.ξAnn ξ)
      rw [mul_div_assoc]
      calc T.annNorm ρ0 σ0 (annOut ρ0 σ0) (T.ξAnn ξ) * (ε / (T.annNorm ρ0 σ0 (annOut ρ0 σ0) (T.ξAnn ξ) + 1))
          < (T.annNorm ρ0 σ0 (annOut ρ0 σ0) (T.ξAnn ξ) + 1) * (ε / (T.annNorm ρ0 σ0 (annOut ρ0 σ0) (T.ξAnn ξ) + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε := by field_simp
    have hpos : 0 < ε / (T.annNorm ρ0 σ0 (annOut ρ0 σ0) (T.ξAnn ξ) + 1) := by
      have := T.annNorm_nonneg (annOut ρ0 σ0) (T.ξAnn ξ); positivity
    obtain ⟨J2, hJ2⟩ := eventually_atTop.1 (((hy₀ (annOut ρ0 σ0)).eventually (gt_mem_nhds hpos)))
    set j := max J1 J2
    have e : x - T.ξAnn ξ * y₀ = (x - T.ξAnn ξ * y j) + T.ξAnn ξ * (y j - y₀) := by ring
    rw [e]
    refine (T.annNorm_add_le _ _ _).trans (max_le (hJ1 j (le_max_left _ _)).le ?_)
    rw [annNorm_mul]
    exact (mul_le_mul_of_nonneg_left (hJ2 j (le_max_right _ _)).le (T.annNorm_nonneg _ _)).trans
      (by rw [← mul_div_assoc]; exact hB.le)
end GroundTheory.PAdicHodge.TeichLift
