-- Prove2me | solution 1 for GlobalTheory.UnramInRay.nonempty_algHom_rayField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:53:55.156058+00:00
-- url     : https://prove2.me/submissions/cfc42709-5b91-472f-9253-a8725143dc5b

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_03.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsModulusTopOfIsTotallyComplex
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyAlgHomRayField
import Theorems.hex_98.hex_12.Thm_GlobalTheory_UnramInRay_isModulus_of_top
import Theorems.hex_ce.hex_1e.Thm_GlobalTheory_Published_rayClassFieldMaximalSt_holds
import Theorems.hex_99.hex_55.Thm_GlobalTheory_UnramModulus_isModulus_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Fld
open GlobalTheory GlobalTheory.UnramInRay
namespace GlobalTheory.UnramInRay
theorem _root_.solution : GlobalArtinReciprocity → ∀ (K L R : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] [Field R] [NumberField R]
    [Algebra K R] (𝔪 : Ideal (𝓞 K)), 𝔪 ≠ ⊥ → IsRayField K R 𝔪 →
    (∀ 𝔭 : HeightOneSpectrum (𝓞 K), UnramIn L 𝔭) → Nonempty (L →ₐ[K] R) := by
  intro H K L R _ _ _ _ _ _ _ _ _ _ 𝔪 hm hR hL
  have := hR.1
  exact rayClassFieldMaximalSt_holds K R L 𝔪 hm hR.2 fun χ =>
    isModulus_of_top (GlobalTheory.UnramModulus.isModulus_top H K L hL χ) hm
end GlobalTheory.UnramInRay
