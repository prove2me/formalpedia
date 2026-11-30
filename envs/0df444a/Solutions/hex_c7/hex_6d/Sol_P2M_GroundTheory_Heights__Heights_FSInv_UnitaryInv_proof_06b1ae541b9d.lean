-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_UnitaryInv_proof_06b1ae541b9d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:41:52.101229+00:00
-- url     : https://prove2.me/submissions/82237940-b082-4b45-9f8c-4483c8e5abba

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_7c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PUnitaryInv
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_66.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1
import Theorems.hex_9e.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_CP_unitaryAct_mk_d923408332ee
import Theorems.hex_f5.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_continuous_iff_987b241a3e2f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
namespace FSInv
open CP
private lemma measurable_lineOf' {N : ℕ} : Measurable (lineOf (N := N)) := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have h : ({0}ᶜ : Set (Fin (N + 1) → ℂ)).domRestrict lineOf =
      fun v => Projectivization.mk' ℂ ⟨v.1, v.2⟩ := by
    funext ⟨v, hv⟩; exact lineOf_of_ne hv
  rw [h]
  exact ProjTopology.continuous_mk'.comp (continuous_subtype_val.subtype_mk _)
private lemma continuous_unitaryAct' {N : ℕ} (U : Matrix.unitaryGroup (Fin (N + 1)) ℂ) :
    Continuous (unitaryAct (N := N) U) := by
  rw [ProjTopology.continuous_iff]
  have h : unitaryAct (N := N) U ∘ Projectivization.mk' ℂ = fun v : {v : Fin (N + 1) → ℂ // v ≠ 0} =>
      Projectivization.mk' ℂ ⟨Matrix.toLin' (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) v.1,
        fun h0 => v.2 (unitary_injective U (by rw [h0, map_zero]))⟩ := by
    funext ⟨v, hv⟩; rfl
  rw [h]
  exact ProjTopology.continuous_mk'.comp
    (((LinearMap.continuous_of_finiteDimensional _).comp continuous_subtype_val).subtype_mk _)
end FSInv
end
end GroundTheory.Heights₂.Heights
end

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
namespace GroundTheory.Heights₂.Heights.FSInv
namespace UnitaryInv
theorem _root_.solution (hE : AmbEq.Statement) (hU : AmbUnitary.Statement) :
    UnitaryInv.Statement := by
  intro N U
  have hUm : Measurable (unitaryAct (N := N) U) := (continuous_unitaryAct' U).measurable
  set L := Matrix.toLin' (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) with hLdef
  have hLm : Measurable L := L.continuous_of_finiteDimensional.measurable
  have hne : ∀ᵐ v ∂ambMeasure N, v ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume 0)
  have hae : unitaryAct U ∘ lineOf =ᵐ[ambMeasure N] lineOf ∘ L := by
    filter_upwards [hne] with v hv
    have hLv : L v ≠ 0 := fun h0 => hv (unitary_injective U (by rw [map_zero]; exact h0))
    simp only [Function.comp_apply, lineOf_of_ne hv, lineOf_of_ne hLv, unitaryAct_mk]
    rfl
  refine ⟨hUm, ?_⟩
  rw [hE N, Measure.map_smul, Measure.map_map hUm measurable_lineOf', Measure.map_congr hae,
    ← Measure.map_map measurable_lineOf' hLm, hU N U]
end UnitaryInv
end GroundTheory.Heights₂.Heights.FSInv
