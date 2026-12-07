-- Prove2me | Theorems.hex_23.hex_b7.Thm_GlobalTheory_Mem_KsBase_exists_base_of_contents
-- name    : GlobalTheory.Mem.KsBase.exists_base_of_contents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:10.134587+00:00
-- url     : https://prove2.me/theorems/23b77c67-bb56-5f54-b379-3e936d130a41
-- title:
--   Ks Base: exists base of contents
-- statement:
--   The Ks Base construction uses the exists base of contents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayFieldLeAndExistsBase.lean#L35-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RayFieldLeAndExistsBase.lean#L35-L120

import Mathlib
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeNormGeneratorOfKummerFieldLeStatement
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBase
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
  GlobalTheory.Mem.FieldsEx
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KsBase

theorem GlobalTheory.Mem.KsBase.exists_base_of_contents (B : Pre) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (hEF : ∀ x, B.host.φ₀ x ∈ F) (hr : rootsField B ≤ F) (hp : rootOne B.host.pde ∈ F)
    (hp' : rootOne B.host.pde' ∈ F) (hh : rootOne (classNumber B.host.E) ∈ F)
    (hc : ∀ 𝔞 : Ideal (𝓞 B.host.E), ∃ β : F,
      Submodule.span (𝓞 F) {β} = Submodule.span (𝓞 F) {x : F | ∃ a ∈ 𝔞, (x : ℂ) = B.host.φ₀ (a : B.host.E)})
    (hk : ∀ j, 1 ≤ j → j ≤ B.R.m → ∀ 𝔞 : Ideal (𝓞 B.host.E), 𝔞 ≠ ⊥ → ∃ β : F, β ≠ 0 ∧
      Submodule.span (𝓞 F) {β} = ∏ g : Tau B.R,
        (Submodule.span (𝓞 F) {x : F | ∃ a ∈ 𝔞, (x : ℂ) = B.host.φ₀ (B.host.sigmaOf g (a : B.host.E))} ^
            (B.R.sigW j).1 *
          Submodule.span (𝓞 F)
            {x : F | ∃ a ∈ 𝔞, (x : ℂ) = B.host.φ₀ (B.host.sigmaOf g (B.host.conj (a : B.host.E)))} ^
            (B.R.sigW j).2) ∧
      ∀ σ : F →+* ℂ, ‖σ β‖ ^ 2 = (Ideal.absNorm 𝔞 : ℝ) ^ ((B.R.sigW j).1 + (B.R.sigW j).2)) :
    ∃ B' : Base, B'.toPre = B ∧ B'.KsC = F := by sorry
