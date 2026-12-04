-- Prove2me | solution 1 for PositivityTheory.KReal.nontrivial_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:07.166264+00:00
-- url     : https://prove2.me/submissions/e437cd33-5400-4cb5-9d17-c1ecae3654df

import Definitions.hex_55.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGraph
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreProj
import Definitions.hex_55.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreNonv
import Theorems.hex_8f.hex_30.Thm_PositivityTheory_KReal_epsB_mul
import Theorems.hex_ee.hex_37.Thm_PositivityTheory_KReal_epsB_self
import Theorems.hex_4e.hex_cf.Thm_PositivityTheory_KReal_epsB_conj
import Theorems.hex_3b.hex_c3.Thm_PositivityTheory_KReal_thetaM_Eab
import Theorems.hex_d5.hex_e7.Thm_PositivityTheory_KReal_dualAct_eq
import Theorems.hex_de.hex_3e.Thm_PositivityTheory_KReal_dualAct_Eab
import Theorems.hex_f3.hex_db.Thm_PositivityTheory_KReal_dualAct_lie
import Theorems.hex_27.hex_2e.Thm_PositivityTheory_KReal_dualAct_adj
import Theorems.hex_1d.hex_58.Thm_PositivityTheory_KReal_cjP_add
import Theorems.hex_f9.hex_e9.Thm_PositivityTheory_KReal_cjP_sub
import Theorems.hex_2c.hex_e7.Thm_PositivityTheory_KReal_cjP_smul
import Theorems.hex_9e.hex_a0.Thm_PositivityTheory_KReal_conj_first_action_comm
import Theorems.hex_82.hex_65.Thm_P2M_PositivityTheory_KReal_fockInner_sub_left__b47db5d98c95
import Theorems.hex_a5.hex_48.Thm_FockRaiseLowInner_fockInner_add_left
import Theorems.hex_be.hex_69.Thm_FockRaiseLowInner_fockInner_add_right
import Theorems.hex_bd.hex_cb.Thm_FockRaiseLowInner_fockInner_smul_left
import Theorems.hex_ca.hex_39.Thm_FockRaiseLowInner_fockInner_smul_right
import Theorems.hex_75.hex_43.Thm_FockRaiseLowInner_fockInner_zero_left
import Theorems.hex_e7.hex_fc.Thm_FockRaiseLowInner_fockInner_zero_right
import Theorems.hex_7b.hex_2c.Thm_PI_FHS_fockInner_add_left
import Theorems.hex_63.hex_f9.Thm_PI_FHS_fockInner_add_right
import Theorems.hex_b1.hex_0b.Thm_PI_FHS_fockInner_self_eq_zero
import Theorems.hex_5b.hex_32.Thm_PI_FHS_fockInner_smul_left
import Theorems.hex_85.hex_a2.Thm_PI_FHS_fockInner_smul_right
import Theorems.hex_6e.hex_1a.Thm_PI_FHS_fockInner_zero_left
import Theorems.hex_2e.hex_81.Thm_PI_FHS_fockInner_zero_right
import Theorems.hex_e8.hex_da.Thm_PositivityTheory_KReal_adj1
import Theorems.hex_1d.hex_51.Thm_PositivityTheory_KReal_fock_inner_adjoint_first
import Theorems.hex_10.hex_19.Thm_PositivityTheory_KReal_graph_map
import Theorems.hex_20.hex_79.Thm_PositivityTheory_KReal_lie1
import Theorems.hex_61.hex_83.Thm_PositivityTheory_KReal_nontrivial_of_form
import Theorems.hex_26.hex_7a.Thm_PositivityTheory_KReal_proj_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
section Dual
variable {p q : ℕ}
end Dual
section Conj
variable {p q r s : ℕ}
end Conj
private theorem fockInner_cjP_fockAct1_thetaM_adjoint {p q r s : ℕ} (Z : Mat p q) (w v : Pol p q r s) :
    fockInner (cjP (fockAct1 p q r s (thetaM p q Z) w)) v = fockInner (cjP w) (fockAct1 p q r s Z v) := by
  induction Z using Matrix.induction_on' with
  | h_zero =>
    simp [cjP, PI.FHS.fockInner_zero_left, PI.FHS.fockInner_zero_right]
  | h_add A B hA hB =>
    rw [map_add, map_add, LinearMap.add_apply, cjP_add, PI.FHS.fockInner_add_left, hA, hB, map_add,
      LinearMap.add_apply, PI.FHS.fockInner_add_right]
  | h_std_basis i j t =>
    have hE : Matrix.single i j t = t • Eab i j := by
      simp [Eab, Matrix.smul_single]
    simp only [hE, map_smul, LinearMap.smul_apply, cjP_smul, PI.FHS.fockInner_smul_left,
      PI.FHS.fockInner_smul_right, Complex.conj_conj, thetaM_Eab, conj_first_action_comm, epsB_conj, fock_inner_adjoint_first]
    rw [← mul_assoc (epsB i j), epsB_mul, epsB_self, one_mul]
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {p q r s : ℕ} (c : ℂ) (c0 : ℚ) (hc : c = c0) (h : PairData p q r s c) :
    Nontrivial (ThC p q r s c) := by
  obtain ⟨lam, x, y, dx, hx0, hy0, hxh, hxw, hxl, hyw, hyl⟩ := h
  subst hc
  have hsb : ∀ a : Ix p q, sameBlock a a := by
    intro a
    rcases a with a | a <;> simp [sameBlock]
  have hsym : ∀ a b : Ix p q, sameBlock a b → sameBlock b a := by
    intro a b
    rcases a with a | a <;> rcases b with b | b <;> simp [sameBlock]
  have hlam : ∀ a, (starRingEnd ℂ) (lam a) = lam a := by
    intro a
    have h1 := fock_inner_adjoint_first a a x x
    rw [hxw a a (hsb a), if_pos rfl, epsB_self, one_mul, PI.FHS.fockInner_smul_left,
      PI.FHS.fockInner_smul_right] at h1
    have hne : fockInner x x ≠ 0 := fun h0 => hx0 (PI.FHS.fockInner_self_eq_zero h0)
    exact mul_right_cancel₀ hne h1
  set ρB := dualAct (fvAct1 p q 0 s) (c0 : ℂ) with hρB
  have hyw' : ∀ a b, sameBlock a b →
      ρB (Eab a b) (cjP y : FV p q 0 s) = (if a = b then lam a else 0) • (cjP y : FV p q 0 s) := by
    intro a b hab
    rw [hρB]
    refine (dualAct_Eab (fvAct1 p q 0 s) (c0 : ℂ) a b (cjP y)).trans ?_
    change (if a = b then (c0 : ℂ) else 0) • cjP y - epsB a b • fockAct1 p q 0 s (Eab b a) (cjP y) =
      (if a = b then lam a else 0) • cjP y
    rw [← conj_first_action_comm, hyw b a (hsym a b hab)]
    by_cases hab' : a = b
    · subst hab'
      rw [if_pos rfl, if_pos rfl, if_pos rfl, cjP_smul, epsB_self, one_smul, map_sub, hlam, map_ratCast,
        sub_smul]
      abel
    · rw [if_neg hab', if_neg hab', if_neg (Ne.symm hab'), zero_smul, zero_smul]
      simp [cjP]
  have hyl' : ∀ (i : Fin p) (j : Fin q), ρB (Eab (Sum.inr j) (Sum.inl i)) (cjP y : FV p q 0 s) = 0 := by
    intro i j
    rw [hρB]
    refine (dualAct_Eab (fvAct1 p q 0 s) (c0 : ℂ) _ _ (cjP y)).trans ?_
    change (if (Sum.inr j : Ix p q) = Sum.inl i then (c0 : ℂ) else 0) • cjP y -
      epsB (Sum.inr j) (Sum.inl i) • fockAct1 p q 0 s (Eab (Sum.inl i) (Sum.inr j)) (cjP y) = 0
    rw [← conj_first_action_comm, hyl i j, if_neg (by simp)]
    simp [cjP]
  obtain ⟨Φ, hΦ, hΦx⟩ := graph_map (fvAct1 p q r 0) ρB (lie1 p q r 0) (dualAct_lie (lie1 p q 0 s) _)
    (adj1 p q r 0) (dualAct_adj (adj1 p q 0 s) c0) lam x (cjP y) hx0 hxw hyw' hxl hyl' (proj_gen x dx hxh)
  obtain ⟨Ψ, hΨ1, hΨ2⟩ : ∃ Ψ : Pol p q r 0 →ₗ[ℂ] Pol p q 0 s,
      (∀ Z u, Ψ (fockAct1 p q r 0 Z u) = ((c0 : ℂ) * Z.trace) • Ψ u - fockAct1 p q 0 s (thetaM p q Z) (Ψ u)) ∧
      Ψ x = cjP y := by
    refine ⟨Φ, fun Z u => ?_, hΦx⟩
    have h1 := hΦ Z u
    rw [hρB, dualAct_eq, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h1
    exact h1
  let b : Pol p q r 0 →ₗ[ℂ] Pol p q 0 s →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun u v => fockInner (cjP (Ψ u)) v)
      (by
        intro u u' v
        rw [map_add, cjP_add, PI.FHS.fockInner_add_left])
      (by
        intro t u v
        rw [map_smul, cjP_smul, PI.FHS.fockInner_smul_left, Complex.conj_conj]
        rfl)
      (by
        intro u v v'
        exact PI.FHS.fockInner_add_right _ _ _)
      (by
        intro t u v
        rw [PI.FHS.fockInner_smul_right]
        rfl)
  refine nontrivial_of_form (c0 : ℂ) b ?_ x y ?_
  · intro Z u v
    change fockInner (cjP (Ψ (fockAct1 p q r 0 Z u))) v + fockInner (cjP (Ψ u)) (fockAct1 p q 0 s Z v) =
      (c0 : ℂ) * Z.trace * fockInner (cjP (Ψ u)) v
    rw [hΨ1, cjP_sub, cjP_smul, fockInner_sub_left', PI.FHS.fockInner_smul_left, Complex.conj_conj,
      fockInner_cjP_fockAct1_thetaM_adjoint]
    ring
  · change fockInner (cjP (Ψ x)) y ≠ 0
    rw [hΨ2]
    intro h0
    apply hy0
    apply PI.FHS.fockInner_self_eq_zero
    simpa [cjP, MvPolynomial.map_map, MvPolynomial.map_id] using h0
end PositivityTheory.KReal
