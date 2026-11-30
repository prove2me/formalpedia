-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_integrable_multi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:31:55.473132+00:00
-- url     : https://prove2.me/submissions/e90bbcf8-8fad-4785-9a37-256cf07fb186

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Theorems.hex_70.hex_c8.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_coeff_of_smooth
import Theorems.hex_2f.hex_a7.Thm_GroundTheory_Automorphic_GodementJacquet_apply_centralPow
import Theorems.hex_79.hex_ef.Thm_GroundTheory_Automorphic_GodementJacquet_exists_bound_of_central
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Automorphic_GodementJacquet_rpow_neg_mul_lt_one
import Theorems.hex_e1.hex_cc.Thm_GroundTheory_Automorphic_GodementJacquet_integrable_of_bound
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr
import Theorems.hex_24.hex_0e.Thm_GroundTheory_Automorphic_GodementJacquet_centralUnif_zpow_mul_comm
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
  {H : Type*} [Group H] {W : Type*} [AddCommGroup W] [Module ℂ W]
variable [∀ n : ℕ, MeasurableSpace (GL (Fin n) F)] [∀ n : ℕ, BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [∀ i, NeZero (d i)] [TopologicalSpace H] [IsTopologicalGroup H]
    (ρ : Representation ℂ ((∀ i, GL (Fin (d i)) F) × H) W) (hρ : IsSmooth ρ) {α : ι → ℂ}
    (hα0 : ∀ i, α i ≠ 0) (hα : ∀ i v, ρ (Pi.mulSingle i (centralUnif F (d i)), 1) v = α i • v)
    (hsupp : ∀ v : W, ∀ ℓ ∈ smoothVectors (Representation.dual ρ),
      ∃ C : Set (∀ i, GL (Fin (d i)) F), IsCompact C ∧
        ∀ x, ℓ (ρ (x, 1) v) ≠ 0 → ∃ j : ι → ℤ, (fun i => centralUnif F (d i) ^ j i) * x ∈ C)
    (μ : ∀ i, Measure (GL (Fin (d i)) F)) [∀ i, (μ i).IsHaarMeasure] :
    ∃ s₁ : ℝ, ∀ Ψ : ∀ i, Matrix (Fin (d i)) (Fin (d i)) F → ℂ, (∀ i, IsSchwartzBruhat (Ψ i)) →
      ∀ w : W, ∀ ℓ ∈ smoothVectors (Representation.dual ρ),
        (∀ s : ℂ, s₁ < s.re → Integrable (multiA ρ Ψ w ℓ s) (Measure.pi μ)) ∧
        (∀ s : ℂ, s.re < -s₁ → Integrable (multiB ρ Ψ w ℓ s) (Measure.pi μ)) := by
  classical
  set q : ℝ := (LocalField.residueCard F : ℝ) with hqdef
  have hq1 : 1 < q := by rw [hqdef]; exact_mod_cast (LocalField.one_lt_residueCard (K := F))
  set L : ι → ℝ := fun i => Real.logb q (‖α i‖ ^ ((d i : ℝ)⁻¹)) with hL
  refine ⟨∑ i, |L i|, fun Ψ hΨ w ℓ hℓ => ?_⟩
  have hLle : ∀ i, |L i| ≤ ∑ i, |L i| := fun i =>
    Finset.single_le_sum (f := fun i => |L i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have hw : w ∈ smoothVectors ρ := hρ w
  have hcont : Continuous fun x : ∀ i, GL (Fin (d i)) F => ℓ (ρ (x, 1) w) :=
    (continuous_coeff_of_smooth ρ hw ℓ).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C, hC, hCs⟩ := hsupp w ℓ hℓ
  have hCi : ∀ i, IsCompact ((fun y : ∀ i, GL (Fin (d i)) F => y i) '' C) := fun i =>
    hC.image (continuous_apply i)
  have hρα : ∀ i, 0 < ‖α i‖ ^ ((d i : ℝ)⁻¹) := fun i =>
    Real.rpow_pos_of_pos (norm_pos_iff.2 (hα0 i)) _
  have hmul : ∀ (j : ι → ℤ) (x : ∀ i, GL (Fin (d i)) F) (v : W),
      ρ ((fun i => centralUnif F (d i) ^ j i) * x, 1) v = (∏ i, α i ^ j i) • ρ (x, 1) v := by
    intro j x v
    rw [show ((fun i => centralUnif F (d i) ^ j i) * x, (1 : H)) =
      ((fun i => centralUnif F (d i) ^ j i), (1 : H)) * (x, 1) by rw [Prod.mk_mul_mk, mul_one],
      map_mul, Module.End.mul_apply, apply_centralPow ρ hα0 hα]
  constructor
  · intro s hs
    obtain ⟨M, hM, hbound⟩ := exists_bound_of_central hcont hα0
      (fun j x => by rw [hmul, map_smul, smul_eq_mul]) hC hCs
    refine integrable_of_bound μ hΨ hcont hCi ?_ hM hρα hbound (fun _ => s) fun i => ?_
    · intro x hx i
      obtain ⟨j, hj⟩ := hCs x hx
      exact ⟨j i, _, hj, rfl⟩
    · refine rpow_neg_mul_lt_one hq1 (hρα i) ?_
      show L i < s.re
      linarith [le_abs_self (L i), hLle i]
  · intro s hs

    have hcont' : Continuous fun x : ∀ i, GL (Fin (d i)) F => ℓ (ρ (x⁻¹, 1) w) :=
      hcont.comp continuous_inv
    have hinvz : ∀ (j : ι → ℤ) (x : ∀ i, GL (Fin (d i)) F),
        ((fun i => centralUnif F (d i) ^ j i) * x)⁻¹ =
          (fun i => centralUnif F (d i) ^ (-j) i) * x⁻¹ := by
      intro j x
      funext i
      show (centralUnif F (d i) ^ j i * x i)⁻¹ = centralUnif F (d i) ^ (-j i) * (x i)⁻¹
      rw [_root_.mul_inv_rev, ← _root_.zpow_neg, centralUnif_zpow_mul_comm]
    have hβ : ∀ (j : ι → ℤ) (x : ∀ i, GL (Fin (d i)) F),
        ℓ (ρ (((fun i => centralUnif F (d i) ^ j i) * x)⁻¹, 1) w) =
          (∏ i, (α i)⁻¹ ^ j i) * ℓ (ρ (x⁻¹, 1) w) := by
      intro j x
      rw [hinvz, hmul, map_smul, smul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Pi.neg_apply, _root_.inv_zpow']
    have hsupp' : ∀ x : ∀ i, GL (Fin (d i)) F, ℓ (ρ (x⁻¹, 1) w) ≠ 0 →
        ∃ j : ι → ℤ, (fun i => centralUnif F (d i) ^ j i) * x ∈ C⁻¹ := by
      intro x hx
      obtain ⟨j, hj⟩ := hCs _ hx
      refine ⟨-j, ?_⟩
      rw [Set.mem_inv, hinvz, neg_neg]
      exact hj
    have hα0' : ∀ i, (α i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hα0 i)
    obtain ⟨M, hM, hbound⟩ := exists_bound_of_central hcont' hα0' hβ hC.inv hsupp'
    have hρα' : ∀ i, 0 < ‖(α i)⁻¹‖ ^ ((d i : ℝ)⁻¹) := fun i =>
      Real.rpow_pos_of_pos (norm_pos_iff.2 (hα0' i)) _
    have hCi' : ∀ i, IsCompact ((fun y : ∀ i, GL (Fin (d i)) F => y i) '' C⁻¹) := fun i =>
      hC.inv.image (continuous_apply i)
    refine integrable_of_bound μ hΨ hcont' hCi' ?_ hM hρα' hbound (fun i => (d i : ℂ) - s)
      fun i => ?_
    · intro x hx i
      obtain ⟨j, hj⟩ := hsupp' x hx
      exact ⟨j i, _, hj, rfl⟩
    · refine rpow_neg_mul_lt_one hq1 (hρα' i) ?_
      have hlog : Real.logb q (‖(α i)⁻¹‖ ^ ((d i : ℝ)⁻¹)) = -L i := by
        rw [norm_inv, Real.inv_rpow (norm_nonneg _), Real.logb_inv]
      rw [hlog]
      have hd : (1 : ℝ) ≤ d i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (d i))
      show -L i < ((d i : ℂ) - s).re
      rw [Complex.sub_re, Complex.natCast_re]
      linarith [neg_abs_le (L i), hLle i]
end GroundTheory.Automorphic.GodementJacquet
