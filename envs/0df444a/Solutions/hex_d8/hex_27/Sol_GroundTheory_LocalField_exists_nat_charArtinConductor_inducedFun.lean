-- Prove2me | solution 1 for GroundTheory.LocalField.exists_nat_charArtinConductor_inducedFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:52:51.254482+00:00
-- url     : https://prove2.me/submissions/5ba11594-fd6d-492d-8612-b0f57db2f782

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Theorems.hex_f2.hex_eb.Thm_GroundTheory_LocalField_artinConductor_eq_charArtinConductor
import Theorems.hex_a2.hex_50.Thm_GroundTheory_LocalField_charArtinConductor_inducedFun
import Theorems.hex_84.hex_a4.Thm_GroundTheory_LocalField_character_charRep
import Theorems.hex_2c.hex_ed.Thm_GroundTheory_LocalField_exists_nat_artinConductor_charRep_eq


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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (M : IntermediateField K L)
    (ψ : (L ≃ₐ[M] L) →* ℂˣ) :
    ∃ n : ℕ, charArtinConductor K L (inducedFun fun h ↦ (ψ h : ℂ)) = n := by
  obtain ⟨m, hm⟩ := exists_nat_artinConductor_charRep_eq ψ
  refine ⟨residueDegree K M * differentExponent K M + residueDegree K M * m, ?_⟩
  have h1 : (fun h ↦ (ψ h : ℂ)) = (charRep ψ).character :=
    funext fun h ↦ (character_charRep ψ h).symm
  rw [h1, charArtinConductor_inducedFun, ← artinConductor_eq_charArtinConductor, hm,
    character_charRep, map_one, Units.val_one]
  push_cast
  ring
end GroundTheory.LocalField
