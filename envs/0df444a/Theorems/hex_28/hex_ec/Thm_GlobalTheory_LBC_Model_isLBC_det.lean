-- Prove2me | Theorems.hex_28.hex_ec.Thm_GlobalTheory_LBC_Model_isLBC_det
-- name    : GlobalTheory.LBC.Model.isLBC_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:44:36.81552+00:00
-- url     : https://prove2.me/theorems/28ec0e23-0c8f-5d59-b730-3fcfd704e6ec
-- title:
--   Model: is LBC det
-- statement:
--   The Model construction uses the is LBC det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L86-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSmallStable.lean#L86-L104

import Mathlib
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open scoped Topology
open GlobalTheory GlobalTheory.LBC GlobalTheory.LBC.Model
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] [Algebra k k']
  [FiniteDimensional k k'] [IsGalois k k']

theorem GlobalTheory.LBC.Model.isLBC_det {s : k' ≃ₐ[k] k'} (hs : ∀ t, t ∈ Subgroup.zpowers s) (n : ℕ) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ)
    (hN : IsSmoothChar (χ.comp (Units.map (Algebra.norm k : k' →* k)))) :
    IsLBC s (detRep (Fin n) χ) (detRep (Fin n) (χ.comp (Units.map (Algebra.norm k : k' →* k)))) := by sorry
