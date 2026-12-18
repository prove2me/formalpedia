-- Prove2me | solution 1 for AuctionDualityCert.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:50:11.771622+00:00
-- url     : https://prove2.me/submissions/ae189105-d6c9-4cfe-932e-a55c76861c1d

import Mathlib
import Definitions.hex_88.hex_a7.Def_DSICCompComp_Supplement_dualFunction
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete


open DSICCompComp.Supplement AuctionDualityCert

namespace ADCCore

variable {n m : ℕ} (E : FiniteSetting n m)

theorem dev_some (v : (k : Fin n) → E.S k) (i : Fin n) (w : E.S i) :
    devProfile E v i (some w) = fun k => some (Function.update v i w k) := by
  funext k
  by_cases h : k = i
  · subst h; simp [devProfile]
  · simp [devProfile, Function.update_of_ne h]

/-- the involution `(v, u) ↦ (update v i u, v i)` -/
def swapEquiv (i : Fin n) : ((k : Fin n) → E.S k) × E.S i ≃ ((k : Fin n) → E.S k) × E.S i where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem sum_swap (i : Fin n) (G : ((k : Fin n) → E.S k) → E.S i → ℝ) :
    ∑ v : (k : Fin n) → E.S k, ∑ u : E.S i, G (Function.update v i u) (v i) =
      ∑ v : (k : Fin n) → E.S k, ∑ w : E.S i, G v w := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (swapEquiv E i) _ _ (fun p => rfl)

theorem jointPMF_pos (v : (k : Fin n) → E.S k) : 0 < jointPMF E v :=
  Finset.prod_pos (fun i _ => E.f_pos i (v i))

/-- utility of truthful bidder `i` at profile `v` -/
def util (sol : LPSolution E) (v : (k : Fin n) → E.S k) (i : Fin n) : ℝ :=
  ∑ j, sol.x (fun k => some (v k)) i j * (v i : Fin m → ℝ) j - sol.p (fun k => some (v k)) i

theorem lagr_i (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hFC : FlowConservation E lam) (i : Fin n) :
    ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      ∑ v, (jointPMF E v * ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j
        - jointPMF E v * sol.p (fun k => some (v k)) i) := by
  have h1 : ∀ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      (∑ w, lam i v w) * util E sol v i - ∑ w : E.S i, lam i v (some w) *
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i) := by
    intro v
    rw [Fintype.sum_option, Fintype.sum_option, add_mul, Finset.sum_mul]
    have hn : dsicSlack E sol v i none = util E sol v i := by
      simp [dsicSlack, hx0, hp0, util]
    have hs : ∀ w, dsicSlack E sol v i (some w) = util E sol v i -
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i) := by
      intro w; simp only [dsicSlack, dev_some, util]
    rw [hn]
    simp only [hs, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [h1, Finset.sum_sub_distrib]
  have h2 := sum_swap E i (fun v w => lam i v (some w) *
        (∑ j, sol.x (fun k => some (Function.update v i w k)) i j * (v i : Fin m → ℝ) j
          - sol.p (fun k => some (Function.update v i w k)) i))
  simp only [Function.update_idem, Function.update_eq_self, Function.update_self] at h2
  rw [← h2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [hFC i v]
  have hf := (jointPMF_pos E v).ne'
  set X : Fin m → ℝ := fun j => sol.x (fun k => some (v k)) i j with hX
  set pp := sol.p (fun k => some (v k)) i with hpp
  set f := jointPMF E v with hfdef
  set la : E.S i → ℝ := fun u => lam i (Function.update v i u) (some (v i)) with hla
  have hS : ∑ j, X j * ∑ u, la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j) =
      ∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j) := by
    rw [show (∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j)) =
        ∑ u, ∑ j, X j * (la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) from
      Finset.sum_congr rfl (fun u _ => by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring))]
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have hΦ : f * ∑ j, X j * virtualValue E lam v i j =
      f * ∑ j, X j * (v i : Fin m → ℝ) j -
        ∑ u, la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j) := by
    rw [← hS]
    have : ∀ j, X j * virtualValue E lam v i j = X j * (v i : Fin m → ℝ) j -
        f⁻¹ * (X j * ∑ u, la u * ((u : Fin m → ℝ) j - (v i : Fin m → ℝ) j)) := by
      intro j; simp only [virtualValue, hla, hfdef]; ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_inv_cancel_left₀ hf]
  have hutil : util E sol v i = ∑ j, X j * (v i : Fin m → ℝ) j - pp := rfl
  rw [hΦ, add_mul, Finset.sum_mul, add_sub_assoc, ← Finset.sum_sub_distrib, hutil]
  have : ∀ u, lam i (Function.update v i u) (some (v i)) * (∑ j, X j * (v i : Fin m → ℝ) j - pp) -
      lam i (Function.update v i u) (some (v i)) *
        (∑ j, sol.x (fun k => some (v k)) i j * (u : Fin m → ℝ) j - pp)
      = -(la u * (∑ j, X j * (u : Fin m → ℝ) j - ∑ j, X j * (v i : Fin m → ℝ) j)) := by
    intro u; simp only [hla, hX]; ring
  simp only [this, Finset.sum_neg_distrib]
  ring

/-- the Lagrangian identity: revenue + ∑ λ·slack = virtual welfare -/
theorem lagr_identity (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hFC : FlowConservation E lam) :
    lpRevenue E sol + ∑ i, ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w =
      ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j := by
  simp only [lagr_i E sol hx0 hp0 lam hFC, lpRevenue]
  rw [Finset.sum_comm (γ := Fin n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  ring

theorem sum_mul_le_posMax {x a : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) :
    ∑ i, x i * a i ≤ max 0 (⨆ i, a i) := by
  have hM : ∀ i, a i ≤ max 0 (⨆ i, a i) :=
    fun i => le_trans (le_ciSup (Finite.bddAbove_range _) i) (le_max_right _ _)
  calc ∑ i, x i * a i ≤ ∑ i, x i * max 0 (⨆ i, a i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hM i) (hx i))
    _ = (∑ i, x i) * max 0 (⨆ i, a i) := by rw [Finset.sum_mul]
    _ ≤ 1 * max 0 (⨆ i, a i) := mul_le_mul_of_nonneg_right hs (le_max_left _ _)
    _ = _ := one_mul _

theorem welfare_le_posMaxSum (X Φ : Fin n → Fin m → ℝ) (hx : ∀ i j, 0 ≤ X i j)
    (hs : ∀ j, ∑ i, X i j ≤ 1) :
    ∑ i, ∑ j, X i j * Φ i j ≤ posMaxSum Φ := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun j _ => sum_mul_le_posMax (fun i => hx i j) (hs j))

/-- approximate Lagrangian bound: revenue ≤ virtual welfare + ∑ λ·e whenever -slack ≤ e -/
theorem rev_le_of_slack (sol : LPSolution E) (hx0 : ∀ v i j, sol.x (devProfile E v i none) i j = 0)
    (hp0 : ∀ v i, sol.p (devProfile E v i none) i = 0) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam)
    (e : (i : Fin n) → ((k : Fin n) → E.S k) → Option (E.S i) → ℝ)
    (he : ∀ i v w, - dsicSlack E sol v i w ≤ e i v w) :
    lpRevenue E sol ≤
      ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j
        + ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
  rw [← lagr_identity E sol hx0 hp0 lam hFC]
  have : - ∑ i, ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w ≤ ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
    have h : ∑ i, ∑ v, ∑ w, lam i v w * (- dsicSlack E sol v i w) ≤
        ∑ i, ∑ v, ∑ w, lam i v w * e i v w := by
      gcongr with i _ v _ w _
      · exact hnn i v w
      · exact he i v w
    simp only [mul_neg, Finset.sum_neg_distrib] at h
    exact h
  linarith

theorem virtualWelfare_le_dualObjective (sol : LPSolution E) (h : InP E sol) (lam : DualVar E) :
    ∑ v, jointPMF E v * ∑ i, ∑ j, sol.x (fun k => some (v k)) i j * virtualValue E lam v i j ≤
      dualObjective E lam := by
  unfold dualObjective
  refine Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left ?_ (jointPMF_pos E v).le)
  exact welfare_le_posMaxSum _ _ (fun i j => h.2.1 v i j) (fun j => h.1 v j)

theorem weak_duality (sol : LPSolution E) (h : InPPlus E sol) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) (hFC : FlowConservation E lam) :
    lpRevenue E sol ≤ dualObjective E lam := by
  have h1 := rev_le_of_slack E sol h.1.2.2.1 h.1.2.2.2 lam hnn hFC (fun _ _ _ => 0)
    (fun i v w => by have := h.2 v i w; linarith)
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h1
  exact h1.trans (virtualWelfare_le_dualObjective E sol h.1 lam)

/-- the trivial flow-conserving dual: all mass straight to the sink -/
noncomputable def sinkDual : DualVar E := fun _ v w =>
  match w with
  | none => jointPMF E v
  | some _ => 0

theorem sinkDual_nonneg : ∀ i v w, 0 ≤ sinkDual E i v w := by
  intro i v w; cases w <;> simp [sinkDual, (jointPMF_pos E v).le]

theorem sinkDual_fc : FlowConservation E (sinkDual E) := by
  intro i v; simp [sinkDual, Fintype.sum_option]

def zeroSol : LPSolution E := ⟨fun _ _ _ => 0, fun _ _ => 0⟩

theorem zeroSol_mem : InPPlus E (zeroSol E) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> intros <;> simp [zeroSol, dsicSlack]

theorem revSet_bdd : BddAbove {r | ∃ sol : LPSolution E, InPPlus E sol ∧ lpRevenue E sol = r} := by
  refine ⟨dualObjective E (sinkDual E), ?_⟩
  rintro r ⟨sol, hs, rfl⟩
  exact weak_duality E sol hs _ (sinkDual_nonneg E) (sinkDual_fc E)

theorem le_discreteRev (sol : LPSolution E) (h : InPPlus E sol) : lpRevenue E sol ≤ discreteRev E :=
  le_csSup (revSet_bdd E) ⟨sol, h, rfl⟩

theorem discreteRev_le (B : ℝ) (h : ∀ sol : LPSolution E, InPPlus E sol → lpRevenue E sol ≤ B) :
    discreteRev E ≤ B :=
  csSup_le ⟨_, zeroSol E, zeroSol_mem E, rfl⟩ (by rintro r ⟨sol, hs, rfl⟩; exact h sol hs)

theorem discreteRev_le_dualObjective (lam : DualVar E) (hnn : ∀ i v w, 0 ≤ lam i v w)
    (hFC : FlowConservation E lam) : discreteRev E ≤ dualObjective E lam :=
  discreteRev_le E _ (fun sol hs => weak_duality E sol hs lam hnn hFC)

end ADCCore


open DSICCompComp.Supplement AuctionDualityCert

namespace ADCL1

variable {n m : ℕ} (E : FiniteSetting n m)

/-- the coefficient of `p_i(v)` in the partial Lagrangian -/
noncomputable def coef (lam : DualVar E) (i : Fin n) (v : (k : Fin n) → E.S k) : ℝ :=
  jointPMF E v - ∑ w, lam i v w + ∑ u : E.S i, lam i (Function.update v i u) (some (v i))

open Classical in
noncomputable def allSome' (r : (k : Fin n) → Option (E.S k)) : Option ((k : Fin n) → E.S k) :=
  if h : ∀ k, (r k).isSome then some (fun k => (r k).get (h k)) else none

theorem allSome'_some (v : (k : Fin n) → E.S k) : allSome' E (fun k => some (v k)) = some v := by
  unfold allSome'; simp

theorem allSome'_none (v : (k : Fin n) → E.S k) (i : Fin n) :
    allSome' E (devProfile E v i none) = none := by
  unfold allSome'
  rw [dif_neg]
  intro h
  have := h i
  simp [devProfile] at this

/-- a mechanism with no allocation and payments `q` -/
noncomputable def paySol (q : (i : Fin n) → ((k : Fin n) → E.S k) → ℝ) : LPSolution E where
  x _ _ _ := 0
  p r i := match allSome' E r with
    | some v => q i v
    | none => 0

theorem paySol_some (q : (i : Fin n) → ((k : Fin n) → E.S k) → ℝ) (v : (k : Fin n) → E.S k)
    (i : Fin n) : (paySol E q).p (fun k => some (v k)) i = q i v := by
  simp [paySol, allSome'_some]

theorem paySol_none (q : (i : Fin n) → ((k : Fin n) → E.S k) → ℝ) (v : (k : Fin n) → E.S k)
    (i : Fin n) : (paySol E q).p (devProfile E v i none) i = 0 := by
  simp [paySol, allSome'_none]

theorem paySol_inP (q : (i : Fin n) → ((k : Fin n) → E.S k) → ℝ) : InP E (paySol E q) := by
  refine ⟨fun v j => by simp [paySol], fun v i j => le_rfl, fun v i j => rfl,
    fun v i => paySol_none E q v i⟩

theorem lagr_pay (lam : DualVar E) (q : (i : Fin n) → ((k : Fin n) → E.S k) → ℝ) :
    lagrangian E lam (paySol E q) = ∑ i, ∑ v, coef E lam i v * q i v := by
  unfold lagrangian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : ∀ v, ∑ w, lam i v w * dsicSlack E (paySol E q) v i w =
      - (∑ w, lam i v w) * q i v + ∑ w : E.S i, lam i v (some w) * q i (Function.update v i w) := by
    intro v
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [dsicSlack, ADCCore.dev_some, paySol_some, paySol_none]
    simp only [paySol, mul_zero, zero_mul, Finset.sum_const_zero, zero_sub]
    have : ∑ x, lam i v (some x) * (-q i v - -q i (Function.update v i x)) =
        -(∑ x, lam i v (some x)) * q i v + ∑ x, lam i v (some x) * q i (Function.update v i x) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [this]; ring
  simp only [h1, Finset.sum_add_distrib, paySol_some]
  have h2 := ADCCore.sum_swap E i (fun v w => lam i v (some w) * q i (Function.update v i w))
  simp only [Function.update_idem, Function.update_eq_self] at h2
  rw [← h2]
  unfold coef
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finset.sum_mul]; ring

theorem fc_iff_coef (lam : DualVar E) : FlowConservation E lam ↔ ∀ i v, coef E lam i v = 0 := by
  unfold FlowConservation coef
  constructor
  · intro h i v; rw [h i v]; ring
  · intro h i v; have := h i v; linarith

theorem lagr_eq_rev (lam : DualVar E) (sol : LPSolution E) :
    lagrangian E lam sol = lpRevenue E sol + ∑ i, ∑ v, ∑ w, lam i v w * dsicSlack E sol v i w := by
  unfold lagrangian lpRevenue
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem lagr_le (lam : DualVar E) (hFC : FlowConservation E lam) (sol : LPSolution E)
    (h : InP E sol) : lagrangian E lam sol ≤ dualObjective E lam := by
  rw [lagr_eq_rev, ADCCore.lagr_identity E sol h.2.2.1 h.2.2.2 lam hFC]
  exact ADCCore.virtualWelfare_le_dualObjective E sol h lam

theorem main (lam : DualVar E) :
    dualFunction E lam < ⊤ ↔ FlowConservation E lam := by
  constructor
  · intro hlt
    by_contra hFC
    rw [fc_iff_coef] at hFC
    push Not at hFC
    obtain ⟨i0, v0, hc⟩ := hFC
    obtain ⟨B, hB, -⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    set c := ∑ i, ∑ v, coef E lam i v * coef E lam i v with hcdef
    have hc0 : coef E lam i0 v0 * coef E lam i0 v0 ≤ c := by
      have h1 : coef E lam i0 v0 * coef E lam i0 v0 ≤ ∑ v, coef E lam i0 v * coef E lam i0 v :=
        Finset.single_le_sum (f := fun v => coef E lam i0 v * coef E lam i0 v)
          (fun v _ => mul_self_nonneg _) (Finset.mem_univ v0)
      have h2 : ∑ v, coef E lam i0 v * coef E lam i0 v ≤ c :=
        Finset.single_le_sum (f := fun i => ∑ v, coef E lam i v * coef E lam i v)
          (fun i _ => Finset.sum_nonneg (fun v _ => mul_self_nonneg _)) (Finset.mem_univ i0)
      linarith
    have hcpos : 0 < c := lt_of_lt_of_le (mul_self_pos.2 hc) hc0
    set s := (|B| + 1) / c
    have hL : lagrangian E lam (paySol E (fun i v => s * coef E lam i v)) = s * c := by
      rw [lagr_pay, hcdef, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    have hsc : s * c = |B| + 1 := by
      simp only [s]; field_simp
    have hle : ((lagrangian E lam (paySol E (fun i v => s * coef E lam i v)) : ℝ) : EReal) ≤
        dualFunction E lam := by
      unfold dualFunction
      exact le_iSup₂ (f := fun (sol : LPSolution E) (_ : InP E sol) =>
        ((lagrangian E lam sol : ℝ) : EReal)) _ (paySol_inP E _)
    have := lt_of_le_of_lt hle hB
    rw [EReal.coe_lt_coe_iff, hL, hsc] at this
    have := le_abs_self B
    linarith
  · intro hFC
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_top (dualObjective E lam))
    unfold dualFunction
    refine iSup₂_le (fun sol h => ?_)
    exact EReal.coe_le_coe_iff.2 (lagr_le E lam hFC sol h)

end ADCL1


open DSICCompComp.Supplement AuctionDualityCert in
theorem solution {n m : ℕ} (E : FiniteSetting n m) (lam : DualVar E)
    (hnn : ∀ i v w, 0 ≤ lam i v w) :
    dualFunction E lam < ⊤ ↔ FlowConservation E lam :=
  ADCL1.main E lam
