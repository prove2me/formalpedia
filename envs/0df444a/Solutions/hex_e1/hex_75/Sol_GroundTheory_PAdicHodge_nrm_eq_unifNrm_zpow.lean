-- Prove2me | solution 1 for GroundTheory.PAdicHodge.nrm_eq_unifNrm_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:49:00.988946+00:00
-- url     : https://prove2.me/submissions/79e31226-05ef-49c9-a3e2-18a4eeb091c2

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Theorems.hex_3b.hex_6f.Thm_GroundTheory_PAdicHodge_nrm_zpow
import Theorems.hex_63.hex_90.Thm_P2M_GroundTheory_PAdicHodge_coe_zpow__6f7f973fea2a
import Theorems.hex_e0.hex_f8.Thm_GroundTheory_PAdicHodge_valuation_le_iff_nrm_le
import Theorems.hex_66.hex_27.Thm_GroundTheory_PAdicHodge_irreducible_unif
import Theorems.hex_88.hex_79.Thm_GroundTheory_PAdicHodge_unif_ne_zero
import Theorems.hex_73.hex_1d.Thm_GroundTheory_LocalField_normalizedValuation_eq_exp_ord
import Theorems.hex_3b.hex_87.Thm_GroundTheory_LocalField_ord_uniformizer
import Theorems.hex_9e.hex_b1.Thm_GroundTheory_LocalField_ord_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable (F : IntermediateField K Ω) [FiniteDimensional K F]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {y : F} (hy : y ≠ 0) : nrm K (y : Ω) = unifNrm F ^ ord y := by
  have hϖ : ((unif F : F)) ≠ 0 := fun h ↦ unif_ne_zero F (by rw [h]; rfl)
  have hpow : ((unif F : F)) ^ ord y ≠ 0 := zpow_ne_zero _ hϖ
  have hord : ord (((unif F : F)) ^ ord y) = ord y := by
    rw [ord_zpow hϖ, ord_uniformizer (irreducible_unif F), mul_one]
  have hv : valuation F y = valuation F (((unif F : F)) ^ ord y) := by
    rw [← normalizedValuation_eq_iff, normalizedValuation_eq_exp_ord hy,
      normalizedValuation_eq_exp_ord hpow, hord]
  have h1 := (valuation_le_iff_nrm_le F _ _).mp hv.le
  have h2 := (valuation_le_iff_nrm_le F _ _).mp hv.ge
  have e : ((((unif F : F)) ^ ord y : F) : Ω) = ((unif F : F) : Ω) ^ ord y :=
    coe_zpow' F _ _
  rw [e, nrm_zpow] at h1 h2
  exact le_antisymm h1 h2
end GroundTheory.PAdicHodge
