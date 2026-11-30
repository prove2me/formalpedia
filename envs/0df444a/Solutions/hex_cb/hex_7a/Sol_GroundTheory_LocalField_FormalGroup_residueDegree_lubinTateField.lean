-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.residueDegree_lubinTateField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:04:04.045139+00:00
-- url     : https://prove2.me/submissions/09402eb7-fece-4575-80ee-9a53efe05ac1

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_de.hex_d3.Def_GroundTheory_LocalFields_UnitsBasic
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Theorems.hex_8f.hex_cd.Thm_GroundTheory_LocalField_FormalGroup_ramificationIndex_lubinTateField
import Theorems.hex_5a.hex_9d.Thm_GroundTheory_LocalField_residueDegree_eq_one_of_ramificationIndex_eq_finrank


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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) {n : ℕ} (hn : 0 < n) :
    residueDegree K (lubinTateField Ω hπ hf n) = 1 :=
  residueDegree_eq_one_of_ramificationIndex_eq_finrank K _
    (ramificationIndex_lubinTateField hπ hf hn)
end GroundTheory.LocalField.FormalGroup
