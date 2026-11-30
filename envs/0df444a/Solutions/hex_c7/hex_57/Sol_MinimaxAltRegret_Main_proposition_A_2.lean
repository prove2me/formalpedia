-- Prove2me | solution 1 for MinimaxAltRegret.Main.proposition_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:15:04.394725+00:00
-- url     : https://prove2.me/submissions/764e2a2e-e2c2-478d-8d37-4fb0d54ce237

import Mathlib
import Definitions.hex_bb.hex_22.Def_MinimaxAltRegret_Main_Experts

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace MinimaxAltRegret.Main.AltB

open MinimaxAltRegret.Main

theorem altCore_deriv (α η : ℝ) (m : ℕ → ℕ → ℝ → ℝ) (Fp : ℝ → ℝ)
    (hm : ∀ j k θ, HasDerivAt (m j k)
      (-η * m (j+1) k θ - (k:ℝ) * m (j+1) (k-1) θ + η * m j k θ * m 1 0 θ) θ)
    (hF : ∀ θ, HasDerivAt Fp (-m 1 0 θ) θ) (θ : ℝ) :
    HasDerivAt (fun θ => Fp θ - α*η*(m 0 2 θ - (m 0 1 θ)^2))
      (-(m 1 0 θ) + 2*α*η*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ)) +
        α*η^2*(2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ))) θ ∧
    HasDerivAt (fun θ => -(m 1 0 θ) + 2*α*η*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ)) +
        α*η^2*(2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ)))
      ((1-2*α)*η*(-(m 1 0 θ)^2 + (m 2 0 θ))
        - 4*α*η^2*(2*(m 0 1 θ)*(m 1 0 θ)^2 - (m 0 1 θ)*(m 2 0 θ) - 2*(m 1 0 θ)*(m 1 1 θ) + (m 2 1 θ))
        - α*η^3*(-3*(m 0 1 θ)^2*(m 1 0 θ)^2 + (m 0 1 θ)^2*(m 2 0 θ) + 4*(m 0 1 θ)*(m 1 0 θ)*(m 1 1 θ)
            - 2*(m 0 1 θ)*(m 2 1 θ) + (m 0 2 θ)*(m 1 0 θ)^2 - 2*(m 1 0 θ)*(m 1 2 θ) + (m 2 2 θ))
        + α*η^3*(-(m 1 0 θ)^2 + (m 2 0 θ))*(-(m 0 1 θ)^2 + (m 0 2 θ))
        + 2*α*η^3*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ))^2) θ := by
  have h10 := hm 1 0 θ; have h01 := hm 0 1 θ; have h02 := hm 0 2 θ
  have h11 := hm 1 1 θ; have h12 := hm 1 2 θ
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_add, Nat.reduceAdd,
    Nat.reduceSub, zero_mul, sub_zero] at h10 h01 h02 h11 h12
  constructor
  · have h := (hF θ).sub ((h02.sub (h01.pow 2)).const_mul (α*η))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat]; norm_num; ring
    · simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  · have h := ((h10.neg.add ((((h01.neg).mul h10).add h11).const_mul (2*α*η))).add
      (((((((h01.pow 2).const_mul 2).mul h10).sub ((h01.const_mul 2).mul h11)).sub (h02.mul h10)).add h12).const_mul (α*η^2)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat]; norm_num; ring
    · simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]


variable {d : ℕ}

lemma ew_sum (hd : 0 < d) (η : ℝ) (R : ExpertVector d) : ∑ i, expertEW η R i = 1 := by
  have hpos : 0 < ∑ j, Real.exp (η * R j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  simp only [expertEW, ← Finset.sum_div]
  exact div_self hpos.ne'

lemma ew_pos (hd : 0 < d) (η : ℝ) (R : ExpertVector d) (i : Fin d) : 0 < expertEW η R i := by
  have hpos : 0 < ∑ j, Real.exp (η * R j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact div_pos (Real.exp_pos _) hpos

/-- unnormalized moments -/
def Nm (η : ℝ) (R ℓ z : ExpertVector d) (j k : ℕ) (θ : ℝ) : ℝ :=
  ∑ i, Real.exp (η * (R i - θ * z i)) * z i ^ j * (ℓ i - θ * z i) ^ k

def mom (η : ℝ) (R ℓ z : ExpertVector d) (j k : ℕ) (θ : ℝ) : ℝ :=
  ∑ i, expertEW η (fun i => R i - θ * z i) i * z i ^ j * (ℓ i - θ * z i) ^ k

lemma Nm00_pos (hd : 0 < d) (η : ℝ) (R ℓ z : ExpertVector d) (θ : ℝ) : 0 < Nm η R ℓ z 0 0 θ := by
  unfold Nm
  simp only [pow_zero, mul_one]
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩

lemma mom_eq (η : ℝ) (R ℓ z : ExpertVector d) (j k : ℕ) (θ : ℝ) :
    mom η R ℓ z j k θ = Nm η R ℓ z j k θ / Nm η R ℓ z 0 0 θ := by
  unfold mom Nm expertEW
  simp only [pow_zero, mul_one, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma hasDerivAt_Nm (η : ℝ) (R ℓ z : ExpertVector d) (j k : ℕ) (θ : ℝ) :
    HasDerivAt (Nm η R ℓ z j k)
      (-η * Nm η R ℓ z (j+1) k θ - (k:ℝ) * Nm η R ℓ z (j+1) (k-1) θ) θ := by
  unfold Nm
  have : ∀ i ∈ Finset.univ, HasDerivAt
      (fun θ => Real.exp (η * (R i - θ * z i)) * z i ^ j * (ℓ i - θ * z i) ^ k)
      (Real.exp (η * (R i - θ * z i)) * (η * (0 - 1 * z i)) * z i ^ j * (ℓ i - θ * z i) ^ k +
        Real.exp (η * (R i - θ * z i)) * z i ^ j * ((k:ℝ) * (ℓ i - θ * z i) ^ (k-1) * (0 - 1 * z i))) θ := by
    intro i _
    have h1 : HasDerivAt (fun θ => η * (R i - θ * z i)) (η * (0 - 1 * z i)) θ :=
      ((hasDerivAt_const θ (R i)).sub ((hasDerivAt_id θ).mul_const (z i))).const_mul η
    have h2 : HasDerivAt (fun θ => ℓ i - θ * z i) (0 - 1 * z i) θ :=
      (hasDerivAt_const θ (ℓ i)).sub ((hasDerivAt_id θ).mul_const (z i))
    exact ((h1.exp.mul_const (z i ^ j)).mul (h2.pow k))
  have h := HasDerivAt.fun_sum this
  refine h.congr_deriv ?_
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma hasDerivAt_mom (hd : 0 < d) (η : ℝ) (R ℓ z : ExpertVector d) (j k : ℕ) (θ : ℝ) :
    HasDerivAt (mom η R ℓ z j k)
      (-η * mom η R ℓ z (j+1) k θ - (k:ℝ) * mom η R ℓ z (j+1) (k-1) θ +
        η * mom η R ℓ z j k θ * mom η R ℓ z 1 0 θ) θ := by
  have hfun : mom η R ℓ z j k = fun θ => Nm η R ℓ z j k θ / Nm η R ℓ z 0 0 θ := by
    funext θ; exact mom_eq η R ℓ z j k θ
  rw [hfun]
  have hZ := Nm00_pos hd η R ℓ z θ
  have h := (hasDerivAt_Nm η R ℓ z j k θ).div (hasDerivAt_Nm η R ℓ z 0 0 θ) hZ.ne'
  refine h.congr_deriv ?_
  simp only [mom_eq, Nat.cast_zero, zero_mul, sub_zero, zero_add]
  field_simp
  ring


def Mq (q z l : Fin d → ℝ) (j k : ℕ) : ℝ := ∑ i, q i * z i ^ j * l i ^ k

lemma exp_ba (q z l : Fin d → ℝ) (c e : ℝ) :
    ∑ i, q i * ((z i - c) * (l i - e)) = (1) * Mq q z l 1 1 + (-e) * Mq q z l 1 0 + (-c) * Mq q z l 0 1 + (c*e) * Mq q z l 0 0 := by
  have key : ∀ i, q i * ((z i - c) * (l i - e)) = (1) * (q i * z i ^ 1 * l i ^ 1) + (-e) * (q i * z i ^ 1 * l i ^ 0) + (-c) * (q i * z i ^ 0 * l i ^ 1) + (c*e) * (q i * z i ^ 0 * l i ^ 0) := fun i => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma exp_ba2 (q z l : Fin d → ℝ) (c e : ℝ) :
    ∑ i, q i * ((z i - c) * (l i - e)^2) = (1) * Mq q z l 1 2 + (-2*e) * Mq q z l 1 1 + (e^2) * Mq q z l 1 0 + (-c) * Mq q z l 0 2 + (2*c*e) * Mq q z l 0 1 + (-c*e^2) * Mq q z l 0 0 := by
  have key : ∀ i, q i * ((z i - c) * (l i - e)^2) = (1) * (q i * z i ^ 1 * l i ^ 2) + (-2*e) * (q i * z i ^ 1 * l i ^ 1) + (e^2) * (q i * z i ^ 1 * l i ^ 0) + (-c) * (q i * z i ^ 0 * l i ^ 2) + (2*c*e) * (q i * z i ^ 0 * l i ^ 1) + (-c*e^2) * (q i * z i ^ 0 * l i ^ 0) := fun i => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma exp_b2 (q z l : Fin d → ℝ) (c e : ℝ) :
    ∑ i, q i * ((z i - c)^2) = (1) * Mq q z l 2 0 + (-2*c) * Mq q z l 1 0 + (c^2) * Mq q z l 0 0 := by
  have key : ∀ i, q i * ((z i - c)^2) = (1) * (q i * z i ^ 2 * l i ^ 0) + (-2*c) * (q i * z i ^ 1 * l i ^ 0) + (c^2) * (q i * z i ^ 0 * l i ^ 0) := fun i => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma exp_b2a (q z l : Fin d → ℝ) (c e : ℝ) :
    ∑ i, q i * ((z i - c)^2 * (l i - e)) = (1) * Mq q z l 2 1 + (-e) * Mq q z l 2 0 + (-2*c) * Mq q z l 1 1 + (2*c*e) * Mq q z l 1 0 + (c^2) * Mq q z l 0 1 + (-c^2*e) * Mq q z l 0 0 := by
  have key : ∀ i, q i * ((z i - c)^2 * (l i - e)) = (1) * (q i * z i ^ 2 * l i ^ 1) + (-e) * (q i * z i ^ 2 * l i ^ 0) + (-2*c) * (q i * z i ^ 1 * l i ^ 1) + (2*c*e) * (q i * z i ^ 1 * l i ^ 0) + (c^2) * (q i * z i ^ 0 * l i ^ 1) + (-c^2*e) * (q i * z i ^ 0 * l i ^ 0) := fun i => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma exp_b2a2 (q z l : Fin d → ℝ) (c e : ℝ) :
    ∑ i, q i * ((z i - c)^2 * (l i - e)^2) = (1) * Mq q z l 2 2 + (-2*e) * Mq q z l 2 1 + (e^2) * Mq q z l 2 0 + (-2*c) * Mq q z l 1 2 + (4*c*e) * Mq q z l 1 1 + (-2*c*e^2) * Mq q z l 1 0 + (c^2) * Mq q z l 0 2 + (-2*c^2*e) * Mq q z l 0 1 + (c^2*e^2) * Mq q z l 0 0 := by
  have key : ∀ i, q i * ((z i - c)^2 * (l i - e)^2) = (1) * (q i * z i ^ 2 * l i ^ 2) + (-2*e) * (q i * z i ^ 2 * l i ^ 1) + (e^2) * (q i * z i ^ 2 * l i ^ 0) + (-2*c) * (q i * z i ^ 1 * l i ^ 2) + (4*c*e) * (q i * z i ^ 1 * l i ^ 1) + (-2*c*e^2) * (q i * z i ^ 1 * l i ^ 0) + (c^2) * (q i * z i ^ 0 * l i ^ 2) + (-2*c^2*e) * (q i * z i ^ 0 * l i ^ 1) + (c^2*e^2) * (q i * z i ^ 0 * l i ^ 0) := fun i => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma exp_a2 (q z l : Fin d → ℝ) (c e : ℝ) :
    ∑ i, q i * ((l i - e)^2) = (1) * Mq q z l 0 2 + (-2*e) * Mq q z l 0 1 + (e^2) * Mq q z l 0 0 := by
  have key : ∀ i, q i * ((l i - e)^2) = (1) * (q i * z i ^ 0 * l i ^ 2) + (-2*e) * (q i * z i ^ 0 * l i ^ 1) + (e^2) * (q i * z i ^ 0 * l i ^ 0) := fun i => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

lemma hasDerivAt_F (hd : 0 < d) (η : ℝ) (hη : η ≠ 0) (R ℓ z : ExpertVector d) (θ : ℝ) :
    HasDerivAt (fun θ => expertF η (fun i => R i - θ * z i)) (-mom η R ℓ z 1 0 θ) θ := by
  have hZ := Nm00_pos hd η R ℓ z θ
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hN : (fun θ => ∑ i, Real.exp (η * (R i - θ * z i))) = Nm η R ℓ z 0 0 := by
    funext θ; simp [Nm]
  have h := (((hasDerivAt_Nm η R ℓ z 0 0 θ).div_const (d:ℝ)).log
    (div_pos hZ hdpos).ne').div_const η
  have hfun : (fun θ => expertF η (fun i => R i - θ * z i)) =
      fun θ => Real.log (Nm η R ℓ z 0 0 θ / d) / η := by
    funext θ; simp only [expertF]; rw [← hN]
  rw [hfun]
  refine h.congr_deriv ?_
  rw [mom_eq]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  field_simp

lemma var_eq (q v : Fin d → ℝ) (hq : ∑ i, q i = 1) :
    expertVariance q v = Mq q v v 0 2 - (Mq q v v 0 1)^2 := by
  have h := exp_a2 q v v 0 (expertMean q v)
  have h0 : Mq q v v 0 0 = 1 := by simp [Mq, hq]
  have h1 : Mq q v v 0 1 = expertMean q v := by simp [Mq, expertMean]
  simp only [expertVariance, expertCentered]
  simp only [expertMean] at h h1 ⊢
  rw [h, h0, ← h1]; ring

lemma G_eq (hd : 0 < d) (α η : ℝ) (R ℓ z : ExpertVector d) :
    expertG α η R ℓ z = fun θ => expertF η (fun i => R i - θ * z i) -
      α*η*(mom η R ℓ z 0 2 θ - (mom η R ℓ z 0 1 θ)^2) := by
  funext θ
  simp only [expertG, expertU]
  rw [var_eq _ _ (ew_sum hd η _)]
  rfl

theorem propA2 (d : ℕ) (hd : 0 < d) (α η : ℝ) (hα : 0 < α) (hη : 0 < η)
    (R ℓ z : ExpertVector d) (hℓ : ∀ i, ℓ i ∈ Set.Icc (-1 : ℝ) 1)
    (hend : ∀ i, ℓ i - z i ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      let q := expertEW η (fun i => R i - θ*z i)
      let a := expertCentered q (fun i => ℓ i - θ*z i)
      let b := expertCentered q z
      HasDerivAt (expertG α η R ℓ z)
        (-expertMean q z + 2*α*η*expertMean q (fun i => b i*a i) +
          α*η^2*expertMean q (fun i => b i*a i^2)) θ ∧
      HasDerivAt (deriv (expertG α η R ℓ z))
        ((1-2*α)*η*expertMean q (fun i => b i^2) -
          4*α*η^2*expertMean q (fun i => b i^2*a i) -
          α*η^3*expertMean q (fun i => b i^2*a i^2) +
          α*η^3*expertMean q (fun i => b i^2)*expertMean q (fun i => a i^2) +
          2*α*η^3*(expertMean q (fun i => b i*a i))^2) θ ∧
      deriv (deriv (expertG α η R ℓ z)) θ ≤
        ((1-2*α)*η + 8*α*η^2 + 3*α*η^3)*expertVariance q z := by
  intro θ hθ q a b
  set m := mom η R ℓ z with hmdef
  have hm : ∀ j k θ, HasDerivAt (m j k)
      (-η * m (j+1) k θ - (k:ℝ) * m (j+1) (k-1) θ + η * m j k θ * m 1 0 θ) θ :=
    fun j k θ => hasDerivAt_mom hd η R ℓ z j k θ
  have hF := fun θ => hasDerivAt_F hd η hη.ne' R ℓ z θ
  have core := fun θ => altCore_deriv α η m _ hm hF θ
  have hG := G_eq hd α η R ℓ z
  rw [← hG] at core
  have hd1 : deriv (expertG α η R ℓ z) = fun θ => -(m 1 0 θ) + 2*α*η*(-(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ)) +
        α*η^2*(2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ)) :=
    funext fun θ => (core θ).1.deriv
  -- moment facts at θ
  set l : Fin d → ℝ := fun i => ℓ i - θ * z i with hl
  have hq1 : ∑ i, q i = 1 := ew_sum hd η _
  have hMq : ∀ j k, Mq q z l j k = m j k θ := fun j k => rfl
  have h00 : m 0 0 θ = 1 := by rw [← hMq]; simp [Mq, hq1]
  have hc : expertMean q z = m 1 0 θ := by rw [← hMq]; simp [Mq, expertMean]
  have he : expertMean q l = m 0 1 θ := by rw [← hMq]; simp [Mq, expertMean]
  have Eba : expertMean q (fun i => b i * a i) = -(m 0 1 θ)*(m 1 0 θ) + (m 1 1 θ) := by
    show ∑ i, q i * ((z i - expertMean q z) * (l i - expertMean q l)) = _
    rw [exp_ba]; simp only [hMq, hc, he, h00]; ring
  have Eba2 : expertMean q (fun i => b i * a i^2) =
      2*(m 0 1 θ)^2*(m 1 0 θ) - 2*(m 0 1 θ)*(m 1 1 θ) - (m 0 2 θ)*(m 1 0 θ) + (m 1 2 θ) := by
    show ∑ i, q i * ((z i - expertMean q z) * (l i - expertMean q l)^2) = _
    rw [exp_ba2]; simp only [hMq, hc, he, h00]; ring
  have Eb2 : expertMean q (fun i => b i^2) = -(m 1 0 θ)^2 + (m 2 0 θ) := by
    show ∑ i, q i * ((z i - expertMean q z)^2) = _
    rw [exp_b2 q z l _ 0]; simp only [hMq, hc, h00]; ring
  have Eb2a : expertMean q (fun i => b i^2 * a i) =
      2*(m 0 1 θ)*(m 1 0 θ)^2 - (m 0 1 θ)*(m 2 0 θ) - 2*(m 1 0 θ)*(m 1 1 θ) + (m 2 1 θ) := by
    show ∑ i, q i * ((z i - expertMean q z)^2 * (l i - expertMean q l)) = _
    rw [exp_b2a]; simp only [hMq, hc, he, h00]; ring
  have Eb2a2 : expertMean q (fun i => b i^2 * a i^2) =
      -3*(m 0 1 θ)^2*(m 1 0 θ)^2 + (m 0 1 θ)^2*(m 2 0 θ) + 4*(m 0 1 θ)*(m 1 0 θ)*(m 1 1 θ)
            - 2*(m 0 1 θ)*(m 2 1 θ) + (m 0 2 θ)*(m 1 0 θ)^2 - 2*(m 1 0 θ)*(m 1 2 θ) + (m 2 2 θ) := by
    show ∑ i, q i * ((z i - expertMean q z)^2 * (l i - expertMean q l)^2) = _
    rw [exp_b2a2]; simp only [hMq, hc, he, h00]; ring
  have Ea2 : expertMean q (fun i => a i^2) = -(m 0 1 θ)^2 + (m 0 2 θ) := by
    show ∑ i, q i * ((l i - expertMean q l)^2) = _
    rw [exp_a2 q z l 0]; simp only [hMq, he, h00]; ring
  have hderiv2 : HasDerivAt (deriv (expertG α η R ℓ z))
        ((1-2*α)*η*expertMean q (fun i => b i^2) -
          4*α*η^2*expertMean q (fun i => b i^2*a i) -
          α*η^3*expertMean q (fun i => b i^2*a i^2) +
          α*η^3*expertMean q (fun i => b i^2)*expertMean q (fun i => a i^2) +
          2*α*η^3*(expertMean q (fun i => b i*a i))^2) θ := by
    rw [hd1, Eb2, Eb2a, Eb2a2, Ea2, Eba]
    exact (core θ).2
  refine ⟨?_, hderiv2, ?_⟩
  · rw [hc, Eba, Eba2]; exact (core θ).1
  · rw [hderiv2.deriv]
    -- bounds
    have hq0 : ∀ i, 0 ≤ q i := fun i => (ew_pos hd η _ i).le
    have hlb : ∀ i, l i ∈ Set.Icc (-1:ℝ) 1 := by
      intro i
      have h1 := hℓ i; have h2 := hend i
      simp only [Set.mem_Icc] at h1 h2 ⊢
      obtain ⟨t0, t1⟩ := hθ
      have : l i = (1 - θ) * ℓ i + θ * (ℓ i - z i) := by simp only [hl]; ring
      rw [this]
      constructor <;> nlinarith
    have hemem : expertMean q l ∈ Set.Icc (-1:ℝ) 1 := by
      simp only [expertMean, Set.mem_Icc]
      constructor
      · calc (-1:ℝ) = ∑ i, q i * (-1) := by rw [← Finset.sum_mul, hq1]; ring
          _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlb i).1 (hq0 i)
      · calc ∑ i, q i * l i ≤ ∑ i, q i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlb i).2 (hq0 i)
          _ = 1 := by rw [← Finset.sum_mul, hq1]; ring
    have ha2 : ∀ i, |a i| ≤ 2 := by
      intro i
      show |l i - expertMean q l| ≤ 2
      have := hlb i; have := hemem
      simp only [Set.mem_Icc] at *
      rw [abs_le]; constructor <;> linarith
    set V := expertMean q (fun i => b i^2) with hV
    set X := expertMean q (fun i => b i^2 * a i)
    set Y := expertMean q (fun i => b i^2 * a i^2)
    set W := expertMean q (fun i => a i^2)
    set Z := expertMean q (fun i => b i * a i)
    have hVar : expertVariance q z = V := rfl
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (sq_nonneg _)
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (sq_nonneg _)
    have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hX : -2 * V ≤ X := by
      simp only [hV, X, expertMean, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (abs_le.mp (ha2 i)).1
      have h0 : 0 ≤ q i * b i ^ 2 := mul_nonneg (hq0 i) (sq_nonneg _)
      nlinarith
    have hW1 : W ≤ 1 := by
      have h := Ea2
      have hM02 : m 0 2 θ ≤ 1 := by
        rw [← hMq]; simp only [Mq, pow_zero, mul_one]
        calc ∑ i, q i * l i ^ 2 ≤ ∑ i, q i * 1 := Finset.sum_le_sum fun i _ => by
              apply mul_le_mul_of_nonneg_left _ (hq0 i)
              have := hlb i; simp only [Set.mem_Icc] at this; nlinarith
          _ = 1 := by rw [← Finset.sum_mul, hq1]; ring
      nlinarith [sq_nonneg (m 0 1 θ)]
    have hZ : Z^2 ≤ V * W := by
      -- weighted Cauchy-Schwarz
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (q i) * b i)
        (fun i => Real.sqrt (q i) * a i)
      have hs : ∀ i, Real.sqrt (q i) ^ 2 = q i := fun i => Real.sq_sqrt (hq0 i)
      simp only [mul_pow, hs] at this
      have e1 : ∑ i, Real.sqrt (q i) * b i * (Real.sqrt (q i) * a i) = Z := by
        simp only [Z, expertMean]; refine Finset.sum_congr rfl fun i _ => ?_
        calc Real.sqrt (q i) * b i * (Real.sqrt (q i) * a i) = Real.sqrt (q i) ^ 2 * (b i * a i) := by ring
          _ = q i * (b i * a i) := by rw [hs i]
      rw [e1] at this
      simpa [V, W, expertMean] using this
    rw [hVar]
    have k1 : 0 ≤ α*η^2*(X + 2*V) := mul_nonneg (by positivity) (by linarith)
    have k2 : 0 ≤ α*η^3*Y := mul_nonneg (by positivity) hY0
    have k3 : 0 ≤ α*η^3*(V*(1-W)) := mul_nonneg (by positivity) (mul_nonneg hV0 (by linarith))
    have hVW : V * W ≤ V := mul_le_of_le_one_right hV0 hW1
    have k4 : 0 ≤ α*η^3*(V - Z^2) := mul_nonneg (by positivity) (by linarith)
    linarith [k1, k2, k3, k4]

end MinimaxAltRegret.Main.AltB

open MinimaxAltRegret.Main in
theorem solution (d : ℕ) (hd : 0 < d) (α η : ℝ) (hα : 0 < α) (hη : 0 < η)
    (R ℓ z : ExpertVector d) (hℓ : ∀ i, ℓ i ∈ Set.Icc (-1 : ℝ) 1)
    (hend : ∀ i, ℓ i - z i ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      let q := expertEW η (fun i => R i - θ*z i)
      let a := expertCentered q (fun i => ℓ i - θ*z i)
      let b := expertCentered q z
      HasDerivAt (expertG α η R ℓ z)
        (-expertMean q z + 2*α*η*expertMean q (fun i => b i*a i) +
          α*η^2*expertMean q (fun i => b i*a i^2)) θ ∧
      HasDerivAt (deriv (expertG α η R ℓ z))
        ((1-2*α)*η*expertMean q (fun i => b i^2) -
          4*α*η^2*expertMean q (fun i => b i^2*a i) -
          α*η^3*expertMean q (fun i => b i^2*a i^2) +
          α*η^3*expertMean q (fun i => b i^2)*expertMean q (fun i => a i^2) +
          2*α*η^3*(expertMean q (fun i => b i*a i))^2) θ ∧
      deriv (deriv (expertG α η R ℓ z)) θ ≤
        ((1-2*α)*η + 8*α*η^2 + 3*α*η^3)*expertVariance q z :=
  MinimaxAltRegret.Main.AltB.propA2 d hd α η hα hη R ℓ z hℓ hend
