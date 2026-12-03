-- Prove2me | solution 1 for GroundTheory.LocalField.maximalAbelianExtension_eq_lubinTateMaxUnramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:33.111602+00:00
-- url     : https://prove2.me/submissions/fa2be4e3-4a78-4c65-a5f1-bbc4b27af26b

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Theorems.hex_fc.hex_93.Thm_GroundTheory_LocalField_isAbelianGalois_of_mul_comm
import Theorems.hex_ea.hex_8f.Thm_GroundTheory_LocalField_exists_le_lubinTateField_sup_unramifiedTower
import Theorems.hex_7a.hex_09.Thm_GroundTheory_LocalField_exists_finite_abelian_mem
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosed Ω] [Algebra.IsSeparable K Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
namespace GroundTheory.LocalField
theorem _root_.solution :
    maximalAbelianExtension K Ω = lubinTateMaxUnramified Ω hπ := by
  have : IsSepClosure K Ω := ⟨inferInstance, inferInstance⟩
  have hf := isLubinTateSeries_ltPoly π
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨L, _, _, hyL⟩ := exists_finite_abelian_mem hy
    obtain ⟨n, m, h⟩ := exists_le_lubinTateField_sup_unramifiedTower hπ hf L
    exact sup_le_sup (lubinTateField_le_lubinTateLimit hπ hf _)
      (unramifiedTower_le_maximalUnramifiedExtension m) (h hyL)
  · refine @le_maximalAbelianExtension K Ω _ _ _ _ _ (isAbelianGalois_of_mul_comm _ fun σ τ =>
      (lubinTateMaxUnramifiedGalEquiv hπ hf).injective (by rw [map_mul, map_mul, mul_comm]))
end GroundTheory.LocalField
