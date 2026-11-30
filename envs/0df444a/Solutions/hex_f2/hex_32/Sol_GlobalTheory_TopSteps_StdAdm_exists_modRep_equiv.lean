-- Prove2me | solution 1 for GlobalTheory.TopSteps.StdAdm.exists_modRep_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:17:20.178034+00:00
-- url     : https://prove2.me/submissions/8d316de3-f4ce-409a-aa58-27eaa82ea11a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
variable {O G : Type} [CommRing O] [Group G]
variable {M N P : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] [AddCommGroup P] [Module O P]
namespace GlobalTheory.TopSteps.StdAdm
theorem _root_.solution (π : Representation O G M) (π' : Representation O G N) (c : O) (p : M →ₗ[O] N)
    (hp : Function.Surjective p) (hk : ∀ x, p x = 0 ↔ x ∈ c • (⊤ : Submodule O M))
    (hg : ∀ g x, p (π g x) = π' g (p x)) :
    ∃ e : QuotSMulTop c M ≃ₗ[O] N, ∀ g x, e (modRep π c g x) = π' g (e x) := by
  have hker : c • (⊤ : Submodule O M) = LinearMap.ker p := by
    ext x; rw [LinearMap.mem_ker, hk]
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (p.quotKerEquivOfSurjective hp), fun g x => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact hg g x
end GlobalTheory.TopSteps.StdAdm
