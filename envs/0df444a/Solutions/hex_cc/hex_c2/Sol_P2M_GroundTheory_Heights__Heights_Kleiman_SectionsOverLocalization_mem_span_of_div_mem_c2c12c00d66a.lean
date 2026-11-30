-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_div_mem_c2c12c00d66a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:20:27.189189+00:00
-- url     : https://prove2.me/submissions/1617e6be-c908-457b-9eda-f85a513ec4df

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (Q' : Submodule A Ω) {m : ℕ} (g : Fin m → Ω)
    (hQQ : Submodule.span A (Set.range g) * Q' = 1) (R : Fin m → Subalgebra S Ω)
    (hR : ∀ j, g j ≠ 0 → R j ≤ Algebra.adjoin S ((A : Set Ω) ∪ Set.range fun b => g b / g j))
    (t : Ω) (ht : ∀ j, g j ≠ 0 → t / g j ∈ R j) : t ∈ Submodule.span A (Set.range g) := by
  classical
  have hone : (1 : Ω) ∈ Submodule.span A (Set.range g) * Q' := by
    rw [hQQ]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  obtain ⟨w, hwQ, hsum⟩ : ∃ w : Fin m → Ω, (∀ b, w b ∈ Q') ∧ ∑ b, g b * w b = 1 := by
    refine Submodule.mul_induction_on
      (C := fun z => ∃ w : Fin m → Ω, (∀ b, w b ∈ Q') ∧ ∑ b, g b * w b = z) hone ?_ ?_
    · intro q hq q' hq'
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hq
      refine ⟨fun b => (a b : Ω) * q', fun b => Q'.smul_mem (a b) hq', ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul]
      ring
    · rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
      refine ⟨w + w', fun b => Q'.add_mem (hw b) (hw' b), ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp [mul_add]
  have hgA : ∀ a b, g a * w b ∈ A := by
    intro a b
    have h := Submodule.mul_mem_mul (Submodule.subset_span ⟨a, rfl⟩ : g a ∈ Submodule.span A (Set.range g))
      (hwQ b)
    rw [hQQ, Submodule.mem_one] at h
    obtain ⟨y, hy⟩ := h
    rw [← hy]
    exact y.2
  have htw : ∀ b, t * w b ∈ A := by
    intro b
    have hM : ∀ j, ∃ M : ℕ, (g j * w j) ^ M * (t * w b) ∈ A := by
      intro j
      by_cases hj : g j = 0
      · exact ⟨1, by simp [hj]⟩
      · have h1 : t / g j ∈ powMulMem A (g j * w j) (hgA j j) := by
          refine ((hR j hj).trans ?_) (ht j hj)
          refine Algebra.adjoin_le ?_
          rintro _ (ha | ⟨c, rfl⟩)
          · exact ⟨0, by simpa using ha⟩
          · refine ⟨1, ?_⟩
            have : (g j * w j) ^ 1 * (g c / g j) = g c * w j := by
              field_simp
            rw [this]
            exact hgA c j
        obtain ⟨M, hM⟩ := h1
        refine ⟨M, ?_⟩
        have : (g j * w j) ^ M * (t * w b) = (g j * w j) ^ M * (t / g j) * (g j * w b) := by
          field_simp
        rw [this]
        exact A.mul_mem hM (hgA j b)
    choose M hM using hM
    let e : Fin m → A := fun j => ⟨g j * w j, hgA j j⟩
    have hspan : Ideal.span (Set.range e) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : A) = ∑ j, e j := Subtype.ext (by simp [e, hsum])
      rw [h1]
      exact Ideal.sum_mem _ fun j _ => Ideal.subset_span ⟨j, rfl⟩
    have hpow := Ideal.span_pow_eq_top _ hspan (∑ j, M j)
    have hle : Ideal.span ((fun a => a ^ (∑ j, M j)) '' Set.range e) ≤ mulMemIdeal A (t * w b) := by
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hj : M j ≤ ∑ j, M j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change ((e j ^ (∑ j, M j) : A) : Ω) * (t * w b) ∈ A
      rw [SubmonoidClass.coe_pow, ← Nat.sub_add_cancel hj, pow_add, mul_assoc]
      exact A.mul_mem (A.pow_mem (hgA j j) _) (hM j)
    rw [hpow] at hle
    have h1 : (1 : A) ∈ mulMemIdeal A (t * w b) := hle Submodule.mem_top
    simpa [mulMemIdeal] using h1
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun b => ⟨t * w b, htw b⟩, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul]
  calc ∑ b, t * w b * g b = t * ∑ b, g b * w b := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    _ = t := by rw [hsum, mul_one]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
