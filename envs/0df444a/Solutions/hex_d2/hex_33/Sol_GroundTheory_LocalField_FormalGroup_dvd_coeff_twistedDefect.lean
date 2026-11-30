-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.dvd_coeff_twistedDefect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:48.667653+00:00
-- url     : https://prove2.me/submissions/fb871744-99bd-45d0-9af8-a40aef509a69

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_19.hex_75.Thm_GroundTheory_LocalField_FormalGroup_map_residue_map_eq_X_pow
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_da.hex_1f.Thm_GroundTheory_LocalField_FormalGroup_isLocalHom_of_map_maximalIdeal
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
  (σ : B →ₐ[A] B)
variable (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hunr hσ
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {π : A} (hπB : Irreducible (algebraMap A B π)) {u : A}
    {f g : PowerSeries A} (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries (u * π) g)
    {ι : Type*} [Finite ι] (φ : MvPowerSeries ι B) (e : ι →₀ ℕ) :
    algebraMap A B π ∣ coeff e (twistedDefect (σ : B →+* B) (PowerSeries.map (algebraMap A B) g)
      (PowerSeries.map (algebraMap A B) f) φ) := by
  classical
  have := isLocalHom_of_map_maximalIdeal hunr
  let := Fintype.ofFinite (ResidueField A)
  obtain ⟨p, hcp, n, hp, hcard⟩ := FiniteField.card' (ResidueField A)
  have := hcp
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField B) p :=
    CharP.of_ringHom_of_ne_zero (ResidueField.map (algebraMap A B)) p hp.ne_zero
  have hq : Nat.card (ResidueField A) = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hq0 : p ^ (n : ℕ) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hmemf : algebraMap A B π ∈ maximalIdeal B :=
    (mem_maximalIdeal _).2 hπB.not_isUnit
  have hmemg : algebraMap A B (u * π) ∈ maximalIdeal B := by
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ hmemf
  have hf0 : PowerSeries.constantCoeff (PowerSeries.map (algebraMap A B) f) = 0 := by
    rw [powerSeries_constantCoeff_map, hf.constantCoeff_eq_zero, map_zero]
  have hcomp : (residue B).comp (σ : B →+* B) =
      (iterateFrobenius (ResidueField B) p n).comp (residue B) := by
    ext x
    simp only [RingHom.comp_apply, iterateFrobenius_def]
    rw [← hq]
    exact hσ x
  rw [← residue_eq_zero_iff_dvd hπB, ← coeff_map]
  set ψ := MvPowerSeries.map (residue B) (dropConst φ)
  have hs : PowerSeries.HasSubst (dropConst φ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_dropConst φ)
  have hs' : PowerSeries.HasSubst ψ := PowerSeries.HasSubst.of_constantCoeff_zero (by
    rw [constantCoeff_map, constantCoeff_dropConst, map_zero])
  have hE := hasSubst_substEach (σ := ι) hf0
  have hmapE : (fun i => MvPowerSeries.map (residue B)
      (substEach (PowerSeries.map (algebraMap A B) f) i : MvPowerSeries ι B)) =
      fun i => X i ^ (p ^ (n : ℕ)) := by
    funext i
    rw [map_substEach, substEach_apply, map_residue_map_eq_X_pow hmemf hf,
      PowerSeries.subst_pow (PowerSeries.HasSubst.X i),
      PowerSeries.subst_X (PowerSeries.HasSubst.X i), hq]
  have hfrob : MvPowerSeries.map (residue B) (MvPowerSeries.map (σ : B →+* B) (dropConst φ)) =
      MvPowerSeries.map (iterateFrobenius (ResidueField B) p n) ψ := by
    ext d
    simp only [coeff_map, ψ]
    exact RingHom.congr_fun hcomp _
  have h3 : subst (fun i => (X i : MvPowerSeries ι (ResidueField B)) ^ (p ^ (n : ℕ)))
      (MvPowerSeries.map (iterateFrobenius (ResidueField B) p n) ψ) =
      MvPowerSeries.map (iterateFrobenius (ResidueField B) p n)
        (subst (fun i => (X i : MvPowerSeries ι (ResidueField B)) ^ (p ^ (n : ℕ))) ψ) := by
    rw [map_subst (HasSubst.X_pow hq0)]
    simp only [map_pow, map_X]
  have h4 := map_iterateFrobenius_expand p hp.ne_zero ψ n
  simp only [expand, coe_substAlgHom] at h4
  rw [twistedDefect, map_sub, map_subst hE, PowerSeries.map_subst hs,
    map_residue_map_eq_X_pow hmemg hg, PowerSeries.subst_pow hs', PowerSeries.subst_X hs', hmapE,
    hfrob, h3, h4, hq, sub_self, map_zero]
end GroundTheory.LocalField.FormalGroup
