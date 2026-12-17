-- Prove2me | solution 1 for GlobalTheory.GalLift.Assembly.read_sum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T09:44:40.607348+00:00
-- url     : https://prove2.me/submissions/ae7a0bad-7b8c-46c5-aa6a-8e6e452750cb

import Mathlib

open MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct InnerProductSpace
noncomputable section
variable {L : Type} [Field L] {G : Type} [Group G] [Fintype G] {C Y H : Type} [AddCommGroup Y] [Module L Y]
  [AddCommGroup H] [Module ℂ H]

theorem solution (σ : L →+* ℂ) (J : Y →ₛₗ[σ] H) (ι : C → Y) (act : G → C → C) (chi : G →* Lˣ) (ρ : Representation ℂ G H)
    (h : ∀ g f, J (ι (act g f)) = σ (chi g : L) • ρ g (J (ι f))) (e : G → L) {n : ℕ} (b : Fin n → L) (f : Fin n → C) :
    J (∑ g, (e g * (((chi g)⁻¹ : Lˣ) : L)) • ∑ k, b k • ι (act g (f k))) =
      ∑ g, σ (e g) • ρ g (∑ k, σ (b k) • J (ι (f k))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smulₛₗ, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hu : σ (((chi g)⁻¹ : Lˣ) : L) * σ (chi g : L) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [map_smulₛₗ, h, map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [map_mul]
  linear_combination (σ (e g) * σ (b k)) * hu
