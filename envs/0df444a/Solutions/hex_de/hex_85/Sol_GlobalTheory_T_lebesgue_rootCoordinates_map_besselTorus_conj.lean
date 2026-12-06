-- Prove2me | solution 1 for GlobalTheory.T.lebesgue_rootCoordinates_map_besselTorus_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:10:59.974688+00:00
-- url     : https://prove2.me/submissions/72ea4701-9ba7-455c-9dca-8122a9cb7454

import Mathlib
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConjStatement
import Theorems.hex_e6.hex_22.Thm_Formalism_FourierDecayAlt_Final_closed_subgroup_general_linear
import Theorems.hex_3d.hex_83.Thm_Formalism_FourierDecayAlt_Final_closed_subgroup_unipotent_radical
import Theorems.hex_1a.hex_15.Thm_Formalism_FourierDecayAlt_Final_compact_conjugation
import Theorems.hex_e5.hex_7c.Thm_Formalism_FourierDecayAlt_Final_d_muNHaar
import Theorems.hex_3d.hex_39.Thm_Formalism_FourierDecayAlt_Final_dilation_jacobian_formula
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_ThA_TorusJac_aT_inv
import Theorems.hex_39.hex_f0.Thm_GlobalTheory_ThA_TorusJac_aT_mem
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ThA_TorusJac_aT_mul
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_ThA_TorusJac_aT_one
import Theorems.hex_e8.hex_a7.Thm_GlobalTheory_ThA_TorusJac_aT_real
import Theorems.hex_96.hex_6f.Thm_GlobalTheory_ThA_TorusJac_aT_unit
import Theorems.hex_95.hex_56.Thm_GlobalTheory_ThA_TorusJac_conj_conj
import Theorems.hex_9c.hex_6e.Thm_GlobalTheory_ThA_TorusJac_conj_cont
import Theorems.hex_3a.hex_fe.Thm_GlobalTheory_ThA_TorusJac_conj_entry
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem contOn : ContinuousOn (aT k r) (Metric.sphere (0 : ℂ) 1) := by
  have : ContinuousOn (dT k r) (Metric.sphere (0 : ℂ) 1) := by
    refine continuousOn_pi.2 fun i => ?_
    unfold dT
    split_ifs
    · fun_prop
    · fun_prop
    · refine ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero _ (star_ne_zero.2 ?_)
      exact ne_zero_of_mem_unit_sphere ⟨x, hx⟩
  exact (Continuous.matrix_diagonal continuous_id).comp_continuousOn this
end GlobalTheory.ThA.TorusJac
end
section
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem circle_compact : IsCompact (aT k r '' Metric.sphere (0 : ℂ) 1) :=
  (isCompact_sphere _ _).image_of_continuousOn contOn
end GlobalTheory.ThA.TorusJac
end
section
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem circle_subgroup : B2.IsClosedSubgroup (aT k r '' Metric.sphere (0 : ℂ) 1) where
  one_mem := ⟨1, by simp, aT_one⟩
  mul_mem := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    refine ⟨a * b, ?_, (aT_mul a b).symm⟩
    simp only [mem_sphere_zero_iff_norm] at *
    rw [norm_mul, ha, hb, mul_one]
  inv_mem := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, ?_, (aT_inv (ne_zero_of_mem_unit_sphere ⟨a, ha⟩)).symm⟩
    simp only [mem_sphere_zero_iff_norm] at *
    rw [norm_inv, ha, inv_one]
  unit := by
    rintro _ ⟨a, ha, rfl⟩
    exact aT_unit (ne_zero_of_mem_unit_sphere ⟨a, ha⟩)
  closed := circle_compact.isClosed
end GlobalTheory.ThA.TorusJac
end
section
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem conj_mem {α : ℂ} (h : α ≠ 0) {n : B.Mat k r} (hn : n ∈ Nset k r) :
    aT k r α * n * (aT k r α)⁻¹ ∈ Nset k r := by
  have hG := Formalism.FourierDecayAlt.Final.closed_subgroup_general_linear k r
  obtain ⟨h1, h2, h3⟩ := hn
  refine ⟨hG.mul_mem _ (hG.mul_mem _ (aT_mem h) _ h1) _ (hG.inv_mem _ (aT_mem h)), fun a i hi => ?_,
    fun i j a b c => ?_⟩
  · exact conj_entry h n _ _ (h2 a i hi)
  · exact conj_entry h n _ _ (h3 i j a b c)
end GlobalTheory.ThA.TorusJac
end
section
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem haar_map_conj (μ : Measure (Mt k r)) (hμ : B.IsHaarOn (Nset k r) μ) (α : ℂ) (h : α ≠ 0) :
    μ.map (conjM (aT k r α)) = ENNReal.ofReal ((‖α‖ ^ B.kap k r)⁻¹) • μ := by
  have hp : 0 < ‖α‖ := norm_pos_iff.2 h
  have hc : (‖α‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hu : α / (‖α‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self hp.ne']
  have e : aT k r α = B.aDil k r ‖α‖ * aT k r (α / (‖α‖ : ℂ)) := by
    rw [← aT_real, aT_mul, mul_div_cancel₀ _ hc]
  have h1 : μ.map (conjM (aT k r (α / (‖α‖ : ℂ)))) = μ := by
    refine Formalism.FourierDecayAlt.Final.compact_conjugation k r _ _ μ (Formalism.FourierDecayAlt.Final.closed_subgroup_unipotent_radical k r) circle_subgroup circle_compact
      ?_ hμ _ ⟨_, hu, rfl⟩
    rintro _ ⟨a, ha, rfl⟩ u hu
    exact conj_mem (ne_zero_of_mem_unit_sphere ⟨a, ha⟩) hu
  rw [e, ← conj_conj, ← Measure.map_map (conj_cont _).measurable (conj_cont _).measurable, h1]
  exact Formalism.FourierDecayAlt.Final.dilation_jacobian_formula k r μ hμ _ hp
end GlobalTheory.ThA.TorusJac
end
section
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
namespace GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem muN_map_conj : ∀ (k r : ℕ) (α : ℂ), α ≠ 0 →
    (D.muN k r).map (conjM (aT k r α)) = ENNReal.ofReal ((‖α‖ ^ B.kap k r)⁻¹) • D.muN k r :=
  fun k r α h => haar_map_conj _ (Formalism.FourierDecayAlt.Final.d_muNHaar k r) α h
end GlobalTheory.ThA.TorusJac
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem solution : ∀ (k r : ℕ) (α : ℂ), α ≠ 0 → (D.muN k r).map (conjM (aT k r α)) = ENNReal.ofReal ((‖α‖ ^ B.kap k r)⁻¹) • D.muN k r := by
  first | exact @GlobalTheory.ThA.TorusJac.muN_map_conj | exact GlobalTheory.ThA.TorusJac.muN_map_conj | (intros; apply GlobalTheory.ThA.TorusJac.muN_map_conj <;> assumption)
