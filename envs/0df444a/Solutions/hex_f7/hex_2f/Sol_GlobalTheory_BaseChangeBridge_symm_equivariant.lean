-- Prove2me | solution 1 for GlobalTheory.BaseChangeBridge.symm_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:13.039247+00:00
-- url     : https://prove2.me/submissions/5c23565f-748e-4d9d-9f18-1d697176413c

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.BaseChangeBridge
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {H : Type} [Group H]
namespace GlobalTheory.BaseChangeBridge
theorem _root_.solution {σ : Representation ℂ H W} {ρ : Representation ℂ H V} (e : W ≃ₗ[ℂ] V)
    (he : ∀ g x, e (σ g x) = ρ g (e x)) (g : H) (y : V) : e.symm (ρ g y) = σ g (e.symm y) :=
  e.injective (by rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply])
end GlobalTheory.BaseChangeBridge
