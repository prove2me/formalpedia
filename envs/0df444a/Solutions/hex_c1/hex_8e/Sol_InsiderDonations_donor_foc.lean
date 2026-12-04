-- Prove2me | solution 1 for InsiderDonations.donor_foc
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:43:37.544566+00:00
-- url     : https://prove2.me/submissions/ecd01240-04ae-40c8-bdfa-bae0c1597639

import Mathlib
import Definitions.hex_2f.hex_33.Def_InsiderDonations_Model

open MeasureTheory ProbabilityTheory

namespace InsiderDonations

variable {m n : ℕ}

lemma max_quad {A B C : ℝ} (hA : A < 0) (x : ℝ) :
    (∀ y, A * y ^ 2 + B * y + C ≤ A * x ^ 2 + B * x + C) ↔ x = -B / (2 * A) := by
  have hA0 : A ≠ 0 := hA.ne
  have key : ∀ y, A * y ^ 2 + B * y + C = A * (y - -B / (2 * A)) ^ 2 + (C - B ^ 2 / (4 * A)) := by
    intro y; field_simp; ring
  constructor
  · intro h
    have h1 := h (-B / (2 * A))
    rw [key, key x] at h1
    have h2 : (x - -B / (2 * A)) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x - -B / (2 * A))]
    have : x - -B / (2 * A) = 0 := by nlinarith [sq_nonneg (x - -B / (2 * A))]
    linarith
  · rintro rfl y
    rw [key, key (-B / (2 * A))]
    nlinarith [sq_nonneg (y - -B / (2 * A))]

instance lawψ_prob (P : Params m n) : IsProbabilityMeasure (lawψ P) := by
  unfold lawψ; infer_instance

instance lawU_prob (P : Params m n) : IsProbabilityMeasure (lawU P) := by
  unfold lawU; infer_instance

instance noiseLaw_prob (P : Params m n) : IsProbabilityMeasure (noiseLaw P) := by
  unfold noiseLaw; infer_instance

lemma integrable_donate (P : Params m n) (s : Profile m n) (k : Fin m) (v : ℝ) :
    Integrable (fun ψ => donate s k v ψ) (lawψ P) := by
  unfold donate lawψ
  exact (integrable_const _).add (IsGaussian.integrable_id.const_mul _)

lemma continuous_donate (s : Profile m n) (k : Fin m) (v : ℝ) :
    Continuous (fun ψ => donate s k v ψ) := by
  unfold donate; fun_prop

lemma integrable_donate_noise (P : Params m n) (s : Profile m n) (k : Fin m) (v : ℝ) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => donate s k v (z.2 k)) (noiseLaw P) := by
  have h1 : Integrable (fun ψv : Fin m → ℝ => donate s k v (ψv k))
      (Measure.pi fun _ : Fin m => lawψ P) :=
    ((measurePreserving_eval (fun _ : Fin m => lawψ P) k).integrable_comp
      (continuous_donate s k v).aestronglyMeasurable).mpr (integrable_donate P s k v)
  unfold noiseLaw
  exact h1.comp_snd (lawU P)

lemma integral_donate_noise (P : Params m n) (s : Profile m n) (k : Fin m) (v : ℝ) :
    ∫ z, donate s k v (z.2 k) ∂(noiseLaw P) = expDonation P s k v := by
  unfold noiseLaw
  rw [integral_fun_snd (f := fun ψv : Fin m → ℝ => donate s k v (ψv k))]
  simp only [probReal_univ, one_smul]
  have hm := (measurePreserving_eval (fun _ : Fin m => lawψ P) k).map_eq
  have h := integral_map (μ := Measure.pi fun _ : Fin m => lawψ P)
    (measurable_pi_apply k).aemeasurable
    (f := fun ψ => donate s k v ψ) (by rw [hm]; exact (continuous_donate s k v).aestronglyMeasurable)
  rw [hm] at h
  exact h.symm

lemma integrable_fst_noise (P : Params m n) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => z.1) (noiseLaw P) := by
  unfold noiseLaw
  exact (show Integrable id (lawU P) by unfold lawU; exact IsGaussian.integrable_id).comp_fst _

lemma integral_fst_noise (P : Params m n) :
    ∫ z : ℝ × (Fin m → ℝ), z.1 ∂(noiseLaw P) = 0 := by
  unfold noiseLaw
  rw [integral_fun_fst (f := fun x : ℝ => x)]
  simp only [probReal_univ, one_smul]
  unfold lawU
  exact integral_id_gaussianReal

lemma integral_affine (P : Params m n) (s : Profile m n) (v c a b : ℝ) (t : Finset (Fin m))
    (w : Fin m → ℝ) :
    ∫ z, (c + a * z.1 + b * ∑ k ∈ t, w k * donate s k v (z.2 k)) ∂(noiseLaw P) =
      c + b * ∑ k ∈ t, w k * expDonation P s k v := by
  have hS : Integrable (fun z : ℝ × (Fin m → ℝ) => ∑ k ∈ t, w k * donate s k v (z.2 k))
      (noiseLaw P) :=
    integrable_finsetSum _ fun k _ => (integrable_donate_noise P s k v).const_mul _
  rw [integral_add (f := fun z : ℝ × (Fin m → ℝ) => c + a * z.1)
      ((integrable_const c).add ((integrable_fst_noise P).const_mul a)) (hS.const_mul b),
    integral_add (f := fun _ : ℝ × (Fin m → ℝ) => c) (integrable_const c)
      ((integrable_fst_noise P).const_mul a),
    integral_const, integral_const_mul, integral_const_mul, integral_fst_noise,
    integral_finsetSum _ fun k _ => (integrable_donate_noise P s k v).const_mul _]
  simp only [probReal_univ, one_smul, mul_zero, add_zero, integral_const_mul,
    integral_donate_noise]

lemma donorPayoff_eq (P : Params m n) (s : Profile m n) (i : Fin m) (v ψ₀ d : ℝ) :
    donorPayoff P s i v ψ₀ d =
      -(s.lam * P.omega * P.τo) * d ^ 2 +
        (-(1 - P.τc) * v + P.τo * (s.α - s.lam * (∑ j, trade s j v) -
          s.lam * P.omega * (∑ k ∈ Finset.univ.erase i, expDonation P s k v)) + ψ₀) * d +
        (P.H i * (1 - P.τc) * v + P.I i - P.I i * P.τo) := by
  have h := integral_affine P s v
    ((P.H i - d) * (1 - P.τc) * v + P.I i -
      (P.I i - (s.α - s.lam * (P.omega * d + ∑ j, trade s j v)) * d) * P.τo + ψ₀ * d)
    (-(s.lam * d * P.τo)) (-(s.lam * d * P.τo)) (Finset.univ.erase i) (fun _ => P.omega)
  have hf : (fun z : ℝ × (Fin m → ℝ) => (P.H i - d) * (1 - P.τc) * v + P.I i -
      (P.I i - price s (z.1 + P.omega * d +
        ∑ k ∈ Finset.univ.erase i, P.omega * donate s k v (z.2 k) +
        ∑ j, trade s j v) * d) * P.τo + ψ₀ * d) =
      fun z => ((P.H i - d) * (1 - P.τc) * v + P.I i -
        (P.I i - (s.α - s.lam * (P.omega * d + ∑ j, trade s j v)) * d) * P.τo + ψ₀ * d)
        + -(s.lam * d * P.τo) * z.1
        + -(s.lam * d * P.τo) * ∑ k ∈ Finset.univ.erase i, P.omega * donate s k v (z.2 k) := by
    funext z; simp only [price]; ring
  rw [donorPayoff, hf, h, ← Finset.mul_sum]
  ring

end InsiderDonations

theorem solution {m n : ℕ} (P : InsiderDonations.Params m n) (hP : P.Standing)
    (hτo : 0 < P.τo)
    (s : InsiderDonations.Profile m n) (hlam : 0 < s.lam) (i : Fin m) (v ψ₀ d : ℝ) :
    (∀ d', InsiderDonations.donorPayoff P s i v ψ₀ d' ≤ InsiderDonations.donorPayoff P s i v ψ₀ d) ↔
      d = (s.α - v * (1 - P.τc) / P.τo) / (2 * s.lam * P.omega) -
        (∑ k ∈ Finset.univ.erase i, InsiderDonations.expDonation P s k v) / 2 -
        (∑ j, InsiderDonations.trade s j v) / (2 * P.omega) +
          ψ₀ / (2 * s.lam * P.omega * P.τo) := by
  obtain ⟨-, -, -, -, -, -, -, hω, -, -, -, -⟩ := hP
  simp_rw [InsiderDonations.donorPayoff_eq]
  rw [InsiderDonations.max_quad (by have := mul_pos (mul_pos hlam hω) hτo; linarith)]
  constructor <;> intro h <;> rw [h] <;> field_simp <;> ring
