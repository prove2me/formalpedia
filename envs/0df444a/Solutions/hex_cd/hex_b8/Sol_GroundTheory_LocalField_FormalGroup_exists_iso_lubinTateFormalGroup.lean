-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.exists_iso_lubinTateFormalGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:48.529171+00:00
-- url     : https://prove2.me/submissions/62a4595e-5fc9-4cd4-ac75-1a200efe184e

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_a4.hex_b0.Thm_GroundTheory_LocalField_FormalGroup_Hom_map_toPowerSeries
import Theorems.hex_8b.hex_5e.Thm_GroundTheory_LocalField_FormalGroup_map_sigma_map_algebraMap
import Theorems.hex_4a.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_powerSeries_map_sigma_map_algebraMap
import Theorems.hex_68.hex_84.Thm_GroundTheory_LocalField_FormalGroup_map_C_mul_X
import Theorems.hex_68.hex_6b.Thm_GroundTheory_LocalField_FormalGroup_coeff_one_C_mul_X
import Theorems.hex_e0.hex_1c.Thm_GroundTheory_LocalField_FormalGroup_constantCoeff_C_mul_X
import Theorems.hex_c7.hex_a4.Thm_GroundTheory_LocalField_FormalGroup_C_unit_eq
import Theorems.hex_86.hex_94.Thm_GroundTheory_LocalField_FormalGroup_isTwistedLift_unique__8694b4
import Theorems.hex_52.hex_e6.Thm_GroundTheory_LocalField_FormalGroup_exists_isTwistedLift
import Theorems.hex_5a.hex_d7.Thm_GroundTheory_LocalField_FormalGroup_IsLubinTateLift_comp_twisted
import Theorems.hex_8a.hex_3e.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_comp_lift
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_1f.hex_6e.Thm_GroundTheory_LocalField_FormalGroup_eq_coeff_of_two_le_order_sub
import Theorems.hex_5d.hex_73.Thm_GroundTheory_LocalField_FormalGroup_exists_units_eq_mul
import Theorems.hex_6b.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_irreducible_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [IsAlgClosed (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
  {π : A} (hπ : Irreducible π) (u : Aˣ) {f g : PowerSeries A}
  (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries (u * π) g)
include hunr hσ hπ hf hg
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution :
    ∃ θ : Iso ((lubinTateFormalGroup hπ hf).map (algebraMap A B))
        ((lubinTateFormalGroup ((irreducible_units_mul u).2 hπ) hg).map (algebraMap A B)),
      IsUnit (PowerSeries.coeff 1 θ.hom.toPowerSeries) ∧
      σ (PowerSeries.coeff 1 θ.hom.toPowerSeries) =
        algebraMap A B u * PowerSeries.coeff 1 θ.hom.toPowerSeries ∧
      PowerSeries.map (σ : B →+* B) θ.hom.toPowerSeries =
        PowerSeries.subst (PowerSeries.map (algebraMap A B) (lubinTateHom hπ hf hf u).toPowerSeries)
          θ.hom.toPowerSeries ∧
      (∀ a : A, θ.hom.comp ((lubinTateHom hπ hf hf a).map (algebraMap A B)) =
        ((lubinTateHom ((irreducible_units_mul u).2 hπ) hg hg a).map (algebraMap A B)).comp
          θ.hom) ∧
      PowerSeries.subst θ.hom.toPowerSeries (PowerSeries.map (algebraMap A B) g) =
        PowerSeries.subst (PowerSeries.map (algebraMap A B) f)
          (PowerSeries.map (σ : B →+* B) θ.hom.toPowerSeries) := by
  have hπ' : Irreducible (u * π) := (irreducible_units_mul u).2 hπ
  have hπB := irreducible_algebraMap hunr hπ
  have hσc : ∀ x, (σ : B →+* B) x = σ x := fun _ => rfl
  have hf0B : PowerSeries.constantCoeff (PowerSeries.map (algebraMap A B) f) = 0 := by
    rw [powerSeries_constantCoeff_map, hf.constantCoeff_eq_zero, map_zero]
  have hg0B : PowerSeries.constantCoeff (PowerSeries.map (algebraMap A B) g) = 0 := by
    rw [powerSeries_constantCoeff_map, hg.constantCoeff_eq_zero, map_zero]

  obtain ⟨η, hη⟩ := exists_units_eq_mul σ hσ hπB (Units.map (algebraMap A B : A →* B) u)
  set ε : B := (η : B)
  have hε : σ ε = algebraMap A B u * ε := by simpa using hη

  obtain ⟨θ, hθ⟩ := exists_isTwistedLift hunr σ hσ hπ u hf hg hε
  have hθ0 : PowerSeries.constantCoeff θ = 0 := hθ.1
  have hθ1 : PowerSeries.coeff 1 θ = ε := by
    have := eq_coeff_of_two_le_order_sub hθ.2.1 (e := Finsupp.single () 1) (by simp)
    change PowerSeries.coeff 1 θ = PowerSeries.coeff 1 (PowerSeries.C ε * PowerSeries.X) at this
    rw [this, coeff_one_C_mul_X]

  have hL : MvPowerSeries.map (algebraMap A B) (sum₂ (![1, 1] : Fin 2 → A)) =
      X 0 + X 1 := by
    rw [linearForm_fin_two]
    simp
  have hFf : IsLubinTateLift (PowerSeries.map (algebraMap A B) f)
      (PowerSeries.map (algebraMap A B) f) (X 0 + X 1)
      (MvPowerSeries.map (algebraMap A B) (lubinTateFormalGroup hπ hf).toPowerSeries) := by
    rw [← hL]
    exact (isLubinTateLift_lubinTateLift hπ hf hf _).map (algebraMap A B) hf.constantCoeff_eq_zero
  have hFg : IsLubinTateLift (PowerSeries.map (algebraMap A B) g)
      (PowerSeries.map (algebraMap A B) g) (X 0 + X 1)
      (MvPowerSeries.map (algebraMap A B) (lubinTateFormalGroup hπ' hg).toPowerSeries) := by
    rw [← hL]
    exact (isLubinTateLift_lubinTateLift hπ' hg hg _).map (algebraMap A B) hg.constantCoeff_eq_zero
  have hHom : ∀ {h h' : PowerSeries A} (hh : IsLubinTateSeries π h) (hh' : IsLubinTateSeries π h')
      (hπ₀ : Irreducible π) (a : A), IsLubinTateLift (PowerSeries.map (algebraMap A B) h)
        (PowerSeries.map (algebraMap A B) h') (PowerSeries.C (algebraMap A B a) * PowerSeries.X)
        (PowerSeries.map (algebraMap A B) (lubinTateHom hπ₀ hh hh' a).toPowerSeries) := by
    intro h h' hh hh' hπ₀ a
    rw [← map_C_mul_X]
    exact (isLubinTateLift_lubinTateHom hπ₀ hh hh' a).map (algebraMap A B) hh'.constantCoeff_eq_zero
  have hHom' : ∀ a : A, IsLubinTateLift (PowerSeries.map (algebraMap A B) g)
        (PowerSeries.map (algebraMap A B) g) (PowerSeries.C (algebraMap A B a) * PowerSeries.X)
        (PowerSeries.map (algebraMap A B) (lubinTateHom hπ' hg hg a).toPowerSeries) := by
    intro a
    rw [← map_C_mul_X]
    exact (isLubinTateLift_lubinTateHom hπ' hg hg a).map (algebraMap A B) hg.constantCoeff_eq_zero
  have uniq := fun {ι : Type} [Finite ι] {ℓ φ ψ : MvPowerSeries ι B} hφ hψ =>
    isTwistedLift_unique hunr σ hσ hπ u hf hg (ℓ := ℓ) (φ := φ) (ψ := ψ) hφ hψ

  have hX : ∀ j : Fin 2, IsTwistedLift (σ : B →+* B) (PowerSeries.map (algebraMap A B) g)
      (PowerSeries.map (algebraMap A B) f) (C ε * X j)
      (PowerSeries.subst (X j : MvPowerSeries (Fin 2) B) θ) := by
    intro j
    have := hθ.comp_lift (σ : B →+* B) hf0B hf0B (v := fun _ : Unit => (X j : MvPowerSeries (Fin 2) B))
      (u := fun _ => X j) (fun _ => isLubinTateLift_X hf0B j) (fun _ => map_X _ _)
    rwa [← PowerSeries.subst_def, ← PowerSeries.subst_def,
      powerSeries_subst_C_mul_X (PowerSeries.HasSubst.X j)] at this
  have hD := hθ.comp_lift (σ : B →+* B) hf0B hf0B
    (v := fun _ : Unit => (X 0 + X 1 : MvPowerSeries (Fin 2) B))
    (u := fun _ => MvPowerSeries.map (algebraMap A B) (lubinTateFormalGroup hπ hf).toPowerSeries)
    (fun _ => hFf) (fun _ => map_sigma_map_algebraMap σ _)
  rw [← PowerSeries.subst_def, ← PowerSeries.subst_def,
    powerSeries_subst_C_mul_X (PowerSeries.HasSubst.of_constantCoeff_zero (by simp))] at hD
  have hE := IsLubinTateLift.comp_twisted (σ : B →+* B) hf0B hg0B hFg
    (map_sigma_map_algebraMap σ _)
    (w := ![C ε * X 0, C ε * X 1])
    (v := ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) B) θ,
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) B) θ])
    (fun j => by fin_cases j <;> simpa using hX _)
  have hs2 : HasSubst (![C ε * X 0, C ε * X 1] : Fin 2 → MvPowerSeries (Fin 2) B) :=
    hasSubst_pair (by simp) (by simp)
  rw [subst_add hs2, subst_X hs2, subst_X hs2] at hE
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at hE
  rw [← mul_add] at hE
  have hDE := uniq hD hE
  let θh : Hom ((lubinTateFormalGroup hπ hf).map (algebraMap A B))
      ((lubinTateFormalGroup hπ' hg).map (algebraMap A B)) :=
    { toPowerSeries := θ
      constantCoeff_eq_zero := hθ0
      map_add := by
        rw [FormalGroup.map_toPowerSeries, FormalGroup.map_toPowerSeries, hDE] }
  let θi := Iso.ofIsUnit θh (by
    change IsUnit (PowerSeries.coeff 1 θ)
    rw [hθ1]
    exact η.isUnit)
  refine ⟨θi, ?_, ?_, ?_, ?_, ?_⟩
  · change IsUnit (PowerSeries.coeff 1 θ)
    rw [hθ1]
    exact η.isUnit
  · change σ (PowerSeries.coeff 1 θ) = _ * PowerSeries.coeff 1 θ
    rw [hθ1, hε]
  ·
    change PowerSeries.map (σ : B →+* B) θ = PowerSeries.subst _ θ
    have h1 := hθ.map (σ : B →+* B) hf0B (powerSeries_map_sigma_map_algebraMap σ f)
      (powerSeries_map_sigma_map_algebraMap σ g)
    have h2 := hθ.comp_lift (σ : B →+* B) hf0B hf0B
      (v := fun _ : Unit => PowerSeries.C (algebraMap A B u) * PowerSeries.X)
      (u := fun _ => PowerSeries.map (algebraMap A B) (lubinTateHom hπ hf hf u).toPowerSeries)
      (fun _ => hHom hf hf hπ u) (fun _ => map_sigma_map_algebraMap σ _)
    rw [← PowerSeries.subst_def, ← PowerSeries.subst_def,
      powerSeries_subst_C_mul_X (PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_C_mul_X _))] at h2
    rw [map_C_mul_X, hσc, hε] at h1
    rw [C_unit_eq, ← mul_assoc, ← map_mul, mul_comm ε] at h2
    exact uniq h1 h2
  ·
    intro a
    apply Hom.ext
    rw [Hom.toPowerSeries_comp, Hom.toPowerSeries_comp, Hom.map_toPowerSeries,
      Hom.map_toPowerSeries]
    change PowerSeries.subst _ θ = PowerSeries.subst θ _
    have h1 := hθ.comp_lift (σ : B →+* B) hf0B hf0B
      (v := fun _ : Unit => PowerSeries.C (algebraMap A B a) * PowerSeries.X)
      (u := fun _ => PowerSeries.map (algebraMap A B) (lubinTateHom hπ hf hf a).toPowerSeries)
      (fun _ => hHom hf hf hπ a) (fun _ => map_sigma_map_algebraMap σ _)
    have h2 := IsLubinTateLift.comp_twisted (σ : B →+* B) hf0B hg0B (hHom' a)
      (map_sigma_map_algebraMap σ _)
      (w := fun _ : Unit => PowerSeries.C ε * PowerSeries.X) (v := fun _ => θ) (fun _ => hθ)
    rw [← PowerSeries.subst_def, ← PowerSeries.subst_def,
      powerSeries_subst_C_mul_X (PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_C_mul_X _))] at h1
    rw [← PowerSeries.subst_def, ← PowerSeries.subst_def,
      powerSeries_subst_C_mul_X (PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_C_mul_X _))] at h2
    rw [C_unit_eq] at h1 h2
    have e : PowerSeries.C ε * (PowerSeries.C (algebraMap A B a) * PowerSeries.X) =
        PowerSeries.C (algebraMap A B a) * (PowerSeries.C ε * PowerSeries.X) := by ring
    rw [e] at h1
    exact uniq h1 h2
  ·
    change PowerSeries.subst θ _ = PowerSeries.subst _ (PowerSeries.map (σ : B →+* B) θ)
    rw [hθ.2.2, subst_substEach_unit]
    rfl
end GroundTheory.LocalField.FormalGroup
